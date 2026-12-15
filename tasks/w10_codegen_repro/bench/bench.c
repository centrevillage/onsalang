/* repro.onsa の生成 C と ref.c を、同じ入力で回して 1 サンプルの ns を比べる。出力がビットで同じかも見る。
 *   bench [秒数] [回数] [出力を書くファイル]
 * 1 つの flow ごとに、初めから終わりまで回すのを「回数」繰り返し、その中央値を出す。 */
#define _POSIX_C_SOURCE 199309L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "repro_table_osc.h"
#include "repro_res_bank.h"
#include "repro_cycle_osc.h"
#include "repro_tuned.h"
#include "ref.h"

#define SR 48000
#define BLOCK 48

static double now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static int cmp_d(const void* a, const void* b) {
  double x = *(const double*)a, y = *(const double*)b;
  return (x > y) - (x < y);
}

/* ブロックごとのつまみ（ゆっくり動く。tuned は 0.2 秒ごとに f1 を 700 と 500 で入れ替える） */
static float morph_at(int b) { return 0.5f + 0.5f * sinf(2.0f * 3.14159265f * 0.2f * (float)(b * BLOCK) / SR); }
static float shape_at(int b) { return 0.5f + 0.5f * sinf(2.0f * 3.14159265f * 0.3f * (float)(b * BLOCK) / SR); }
static float f1_at(int b) { return ((b / 200) % 2) ? 500.0f : 700.0f; }

typedef void (*run_fn)(const float* x, float* out, int blocks);

static _Alignas(16) unsigned char st_table[REPRO_TABLE_OSC_SIZE];
static _Alignas(16) unsigned char st_bank[REPRO_RES_BANK_SIZE];
static _Alignas(16) unsigned char st_cycle[REPRO_CYCLE_OSC_SIZE];
static _Alignas(16) unsigned char st_tuned[REPRO_TUNED_SIZE];

static void onsa_table(const float* x, float* out, int blocks) {
  (void)x;
  repro_table_osc* s = (repro_table_osc*)st_table;
  if (repro_table_osc_init(s, NULL, SR) != 0) abort();
  for (int b = 0; b < blocks; b++) {
    repro_table_osc_params p = { 220.0f, morph_at(b) };
    if (repro_table_osc_process(s, &p, out + b * BLOCK, BLOCK) != 0) abort();
  }
}
static void ref_table_run(const float* x, float* out, int blocks) {
  (void)x;
  ref_table_osc s;
  ref_table_osc_init(&s, SR);
  for (int b = 0; b < blocks; b++) ref_table_osc_process(&s, 220.0f, morph_at(b), out + b * BLOCK, BLOCK);
}
static void onsa_bank(const float* x, float* out, int blocks) {
  repro_res_bank* s = (repro_res_bank*)st_bank;
  if (repro_res_bank_init(s, NULL, SR) != 0) abort();
  repro_res_bank_params p = { 0.5f };
  for (int b = 0; b < blocks; b++) {
    if (repro_res_bank_process(s, &p, x + b * BLOCK, out + b * BLOCK, BLOCK) != 0) abort();
  }
}
static void ref_bank_run(const float* x, float* out, int blocks) {
  ref_res_bank s;
  ref_res_bank_init(&s, SR);
  for (int b = 0; b < blocks; b++) ref_res_bank_process(&s, 0.5f, x + b * BLOCK, out + b * BLOCK, BLOCK);
}
static void onsa_cycle(const float* x, float* out, int blocks) {
  (void)x;
  repro_cycle_osc* s = (repro_cycle_osc*)st_cycle;
  if (repro_cycle_osc_init(s, NULL, SR) != 0) abort();
  for (int b = 0; b < blocks; b++) {
    repro_cycle_osc_params p = { 110.0f, shape_at(b) };
    if (repro_cycle_osc_process(s, &p, out + b * BLOCK, BLOCK) != 0) abort();
  }
}
static void ref_cycle_run(const float* x, float* out, int blocks) {
  (void)x;
  static ref_cycle_osc s;
  ref_cycle_osc_init(&s, SR);
  for (int b = 0; b < blocks; b++) ref_cycle_osc_process(&s, 110.0f, shape_at(b), out + b * BLOCK, BLOCK);
}
static void onsa_tuned(const float* x, float* out, int blocks) {
  repro_tuned* s = (repro_tuned*)st_tuned;
  if (repro_tuned_init(s, NULL, SR) != 0) abort();
  for (int b = 0; b < blocks; b++) {
    repro_tuned_params p = { f1_at(b), 1200.0f, 2600.0f, 100.0f };
    if (repro_tuned_process(s, &p, x + b * BLOCK, out + b * BLOCK, BLOCK) != 0) abort();
  }
}
static void ref_tuned_run(const float* x, float* out, int blocks) {
  ref_tuned s;
  ref_tuned_init(&s, SR);
  for (int b = 0; b < blocks; b++) ref_tuned_process(&s, f1_at(b), 1200.0f, 2600.0f, 100.0f, x + b * BLOCK, out + b * BLOCK, BLOCK);
}

static double timed(run_fn f, const float* x, float* out, int blocks, int repeats) {
  double* t = malloc(sizeof(double) * (size_t)repeats);
  f(x, out, blocks); /* 温め */
  for (int r = 0; r < repeats; r++) {
    double t0 = now_ns();
    f(x, out, blocks);
    t[r] = (now_ns() - t0) / (double)(blocks * BLOCK);
  }
  qsort(t, (size_t)repeats, sizeof(double), cmp_d);
  double m = t[repeats / 2];
  free(t);
  return m;
}

int main(int argc, char** argv) {
  double seconds = argc > 1 ? atof(argv[1]) : 10.0;
  int repeats = argc > 2 ? atoi(argv[2]) : 7;
  const char* dump = argc > 3 ? argv[3] : NULL;
  const char* only = getenv("ONLY"); /* callgrind 用に 1 つだけ回す: table / bank / cycle / tuned と onsa / ref */
  int blocks = (int)(seconds * SR / BLOCK);
  int n = blocks * BLOCK;
  float* x = malloc(sizeof(float) * (size_t)n);
  float* a = malloc(sizeof(float) * (size_t)n);
  float* b = malloc(sizeof(float) * (size_t)n);
  uint32_t seed = 12345u;
  for (int i = 0; i < n; i++) {
    seed ^= seed << 13; seed ^= seed >> 17; seed ^= seed << 5;
    x[i] = (float)(seed >> 8) * (2.0f / 16777216.0f) - 1.0f;
  }
  struct { const char* name; run_fn onsa, ref; } cases[] = {
    { "table", onsa_table, ref_table_run },
    { "bank", onsa_bank, ref_bank_run },
    { "cycle", onsa_cycle, ref_cycle_run },
    { "tuned", onsa_tuned, ref_tuned_run },
  };
  FILE* df = dump ? fopen(dump, "wb") : NULL;
  if (only) {
    for (size_t c = 0; c < sizeof cases / sizeof cases[0]; c++) {
      char key[32];
      snprintf(key, sizeof key, "%s/onsa", cases[c].name);
      if (strcmp(only, key) == 0) cases[c].onsa(x, a, blocks);
      snprintf(key, sizeof key, "%s/ref", cases[c].name);
      if (strcmp(only, key) == 0) cases[c].ref(x, a, blocks);
    }
    return 0;
  }
  printf("# ns per sample (median of %d runs, %.0f s each, block %d, %d Hz)\n", repeats, seconds, BLOCK, SR);
  printf("%-6s %8s %8s %6s %s\n", "flow", "onsa", "ref", "ratio", "bit-exact");
  for (size_t c = 0; c < sizeof cases / sizeof cases[0]; c++) {
    double to = timed(cases[c].onsa, x, a, blocks, repeats);
    double tr = timed(cases[c].ref, x, b, blocks, repeats);
    int same = memcmp(a, b, sizeof(float) * (size_t)n) == 0;
    printf("%-6s %8.2f %8.2f %6.2f %s\n", cases[c].name, to, tr, to / tr, same ? "yes" : "NO");
    if (df) fwrite(a, sizeof(float), (size_t)n, df);
  }
  if (df) fclose(df);
  return 0;
}
