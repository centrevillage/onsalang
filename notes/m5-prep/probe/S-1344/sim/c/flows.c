/* S-1344 probe: the flows of ../main.onsa, each with the host libm (`_l`, what the C backend
 * gives) and with the musl port of std/math/soft.onsa compiled to C (`_s`, the bits the
 * interpreter gives), with the stimuli of crates/onsa_tests/src/conformance.rs (impulse,
 * silence, noise; 2 blocks of 2048; 48 kHz). Per sample: A = the distance of scalar.rs
 * (`to_bits` difference), B = the count of S-1344 (1) (+0 = -0, sign-magnitude lattice). */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include "s_res_l.h"
#include "s_res_s.h"
#include "s_lp_l.h"
#include "s_lp_s.h"
#include "s_hp_l.h"
#include "s_hp_s.h"
#include "s_tfb_l.h"
#include "s_tfb_s.h"
#include "s_osc_l.h"
#include "s_osc_s.h"
#include "s_zs_l.h"
#include "s_zs_s.h"
#include "s_resc.h"
#include "s_lpc.h"
#include "s_hpc.h"
#include "s_s.h"

#define FRAMES 4096
#define BLOCK 2048
#define SR 48000.0f
#define STIM 3

static uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static uint64_t distA(float a, float b) {
  if (isnan(a) || isnan(b)) return (isnan(a) && isnan(b)) ? 0 : UINT64_MAX;
  int64_t d = (int64_t)f2u(a) - (int64_t)f2u(b);
  return (uint64_t)(d < 0 ? -d : d);
}
static int64_t ord(float a) { uint32_t u = f2u(a); int64_t m = u & 0x7fffffff; return (u >> 31) ? -m : m; }
static uint64_t distB(float a, float b) {
  if (isnan(a) || isnan(b)) return (isnan(a) && isnan(b)) ? 0 : UINT64_MAX;
  int64_t d = ord(a) - ord(b);
  return (uint64_t)(d < 0 ? -d : d);
}

static float stim[STIM][FRAMES];
static void make_stimuli(void) {
  memset(stim, 0, sizeof stim);
  stim[0][0] = 1.0f;
  uint32_t x = 12345;
  for (int n = 0; n < FRAMES; n++) {
    x = x * 1664525u + 1013904223u;
    stim[2][n] = (float)(x >> 8) / 16777216.0f - 0.5f;
  }
}

typedef struct {
  uint64_t maxA, maxB, maxB_big, maxB_head, maxB_tail;
  long differ, gt2, gt4, signflip, pmzero, nan_mismatch;
  double sig, err, maxabs, peak;
} Stats;

static void stats_add(Stats* st, const float* l, const float* s) {
  double peak = 0;
  for (int n = 0; n < FRAMES; n++) if (fabs(l[n]) > peak) peak = fabs(l[n]);
  if (peak > st->peak) st->peak = peak;
  for (int n = 0; n < FRAMES; n++) {
    uint64_t a = distA(l[n], s[n]), b = distB(l[n], s[n]);
    if (a == UINT64_MAX) { st->nan_mismatch++; continue; }
    if (a) st->differ++;
    if (a > st->maxA) st->maxA = a;
    if (b > st->maxB) st->maxB = b;
    if (b > 2) st->gt2++;
    if (b > 4) st->gt4++;
    if (fabs(l[n]) >= 1e-3 * peak && b > st->maxB_big) st->maxB_big = b;
    if (n < 256 && b > st->maxB_head) st->maxB_head = b;
    if (n >= FRAMES - 256 && b > st->maxB_tail) st->maxB_tail = b;
    if (a && (f2u(l[n]) >> 31) != (f2u(s[n]) >> 31)) st->signflip++;
    if (l[n] == 0.0f && s[n] == 0.0f && a) st->pmzero++;
    double d = (double)l[n] - (double)s[n];
    st->sig += (double)l[n] * l[n];
    st->err += d * d;
    if (fabs(d) > st->maxabs) st->maxabs = fabs(d);
  }
}
static double snr(const Stats* st) { return st->err == 0 ? INFINITY : 10 * log10(st->sig / st->err); }

static _Alignas(64) unsigned char mem_l[4096], mem_s[4096];
static float out_l[FRAMES], out_s[FRAMES];

/* Run flow X (params set by SETP on `p`) for every stimulus into out. */
#define RUN(X, SETP, OUT)                                                       \
  do {                                                                          \
    X* st_ = (X*)(void*)(OUT == out_l ? mem_l : mem_s);                          \
    if (X##_init(st_, NULL, SR) != 0) { fprintf(stderr, #X " init\n"); exit(1); } \
    X##_params p; X##_params_default(&p); SETP;                                  \
    for (int b_ = 0; b_ < FRAMES / BLOCK; b_++)                                  \
      if (X##_process(st_, &p, cur + b_ * BLOCK, OUT + b_ * BLOCK, BLOCK) != 0) { \
        fprintf(stderr, #X " process\n"); exit(1); }                             \
  } while (0)

#define PAIR(L, SETP, S, ST)                      \
  do {                                            \
    for (int k_ = 0; k_ < STIM; k_++) {           \
      const float* cur = stim[k_];                \
      RUN(L, SETP, out_l); RUN(S, SETP, out_s);   \
      stats_add(&(ST), out_l, out_s);             \
    }                                             \
  } while (0)

static void print_row(const char* name, const char* par, const Stats* st) {
  printf("%-5s %-28s maxA=%-11llu maxB=%-11llu maxB(|y|>=1e-3 peak)=%-9llu head=%-6llu tail=%-9llu differ=%-6ld B>2=%-6ld B>4=%-6ld signflip=%-4ld +-0=%-3ld nan=%ld maxabs=%.3g peak=%.3g SNR=%.1f dB\n",
         name, par, (unsigned long long)st->maxA, (unsigned long long)st->maxB, (unsigned long long)st->maxB_big,
         (unsigned long long)st->maxB_head, (unsigned long long)st->maxB_tail, st->differ, st->gt2, st->gt4,
         st->signflip, st->pmzero, st->nan_mismatch, st->maxabs, st->peak, snr(st));
}

/* A summary of a sweep: how many points pass each rule. */
typedef struct { long n, coef_differ, out_differ, A2, B2, B4, Bbig4, snr60, snr80; double minsnr; uint64_t worstB; char worst[64]; } Sweep;
static void sweep_add(Sweep* w, const Stats* st, int coef_differ, const char* par) {
  w->n++;
  if (coef_differ) w->coef_differ++;
  if (st->maxA) w->out_differ++;
  if (st->maxA <= 2) w->A2++;
  if (st->maxB <= 2) w->B2++;
  if (st->maxB <= 4) w->B4++;
  if (st->maxB_big <= 4) w->Bbig4++;
  double s = snr(st);
  if (s >= 60) w->snr60++;
  if (s >= 80) w->snr80++;
  if (w->n == 1 || s < w->minsnr) w->minsnr = s;
  if (st->maxB >= w->worstB) { w->worstB = st->maxB; snprintf(w->worst, sizeof w->worst, "%s", par); }
}
static void sweep_print(const char* name, const Sweep* w) {
  printf("SWEEP %-5s points=%ld coef/func-differ=%ld out-differ=%ld | pass: A<=2 %ld, B<=2 %ld, B<=4 %ld, B<=4 on |y|>=1e-3peak %ld, SNR>=60dB %ld, SNR>=80dB %ld | min SNR %.1f dB | worst B %llu at %s\n",
         name, w->n, w->coef_differ, w->out_differ, w->A2, w->B2, w->B4, w->Bbig4, w->snr60, w->snr80, w->minsnr,
         (unsigned long long)w->worstB, w->worst);
}

static int verbose = 0;

int main(int argc, char** argv) {
  if (argc > 1 && !strcmp(argv[1], "-v")) verbose = 1;
  make_stimuli();
  char par[64];

  /* resonator §17.3: fc log-spaced over 20..20000 (60 points) x bw */
  {
    static const float bws[] = {1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000};
    Sweep w = {0};
    for (int i = 0; i < 60; i++) {
      float fc = (float)(20.0 * pow(1000.0, i / 59.0));
      for (unsigned j = 0; j < sizeof bws / sizeof bws[0]; j++) {
        float bw = bws[j];
        Stats st = {0};
        PAIR(s_res_l, (p.fc = fc, p.bw = bw), s_res_s, st);
        float ra = -(3.14159265358979323846f * bw) / SR, wa = (2.0f * 3.14159265358979323846f * fc) / SR;
        int cd = s_fl_expf(ra) != s_fs_expf(ra) || s_fl_cosf(wa) != s_fs_cosf(wa);
        snprintf(par, sizeof par, "fc=%g bw=%g%s", fc, bw, cd ? " (coef differs)" : "");
        sweep_add(&w, &st, cd, par);
        if (verbose && st.maxA) print_row("res", par, &st);
      }
    }
    sweep_print("res", &w);
  }
  /* one-pole lowpass and highpass by subtraction: t log-spaced over 1e-4..10 s */
  {
    Sweep wl = {0}, wh = {0};
    for (int i = 0; i < 300; i++) {
      float t = (float)(1e-4 * pow(1e5, i / 299.0));
      float arg = -1.0f / (t * SR);
      int cd = s_fl_expf(arg) != s_fs_expf(arg);
      Stats sl = {0}, sh = {0};
      PAIR(s_lp_l, p.t = t, s_lp_s, sl);
      PAIR(s_hp_l, p.t = t, s_hp_s, sh);
      snprintf(par, sizeof par, "t=%g%s", t, cd ? " (coef differs)" : "");
      sweep_add(&wl, &sl, cd, par);
      sweep_add(&wh, &sh, cd, par);
      if (verbose && sl.maxA) print_row("lp", par, &sl);
      if (verbose && sh.maxA) print_row("hp", par, &sh);
    }
    sweep_print("lp", &wl);
    sweep_print("hp", &wh);
  }
  /* tanh in the feedback: g over 0..3 */
  {
    Sweep w = {0};
    for (int i = 0; i <= 300; i++) {
      float g = 3.0f * i / 300.0f;
      Stats st = {0};
      PAIR(s_tfb_l, p.g = g, s_tfb_s, st);
      snprintf(par, sizeof par, "g=%g", g);
      sweep_add(&w, &st, st.maxA != 0, par);
      if (verbose && st.maxA) print_row("tfb", par, &st);
    }
    sweep_print("tfb", &w);
  }
  /* sine oscillator: f log-spaced over 20..20000 */
  {
    Sweep w = {0};
    for (int i = 0; i < 300; i++) {
      float f = (float)(20.0 * pow(1000.0, i / 299.0));
      Stats st = {0};
      PAIR(s_osc_l, p.f = f, s_osc_s, st);
      snprintf(par, sizeof par, "f=%g", f);
      sweep_add(&w, &st, st.maxA != 0, par);
      if (verbose && st.maxA) print_row("osc", par, &st);
    }
    sweep_print("osc", &w);
  }
  /* the sign of a zero: k = the port's exp(p), at points p where the two exp differ */
  {
    int found = 0;
    for (int i = 0; i < 100000 && found < 3; i++) {
      float pp = 0.3f + 0.7f * i / 100000.0f;
      float el = s_fl_tanhf(pp), es = s_fs_tanhf(pp);
      if (el == es) continue;
      Stats st = {0};
      PAIR(s_zs_l, (p.p = pp, p.k = es), s_zs_s, st);
      snprintf(par, sizeof par, "p=%a k=port tanh(p) (libm %s)", pp, el > es ? "+1" : "-1");
      print_row("zs", par, &st);
      found++;
    }
  }
  /* the real pairs where the two cosf differ: fc on a fine grid, the first 60 points where they differ */
  {
    static const float bws[] = {1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000};
    Sweep w = {0};
    int got = 0;
    for (float fc = 20.0f; fc <= 20000.0f && got < 60; fc += 3.7f) {
      float wa = (2.0f * 3.14159265358979323846f * fc) / SR;
      if (s_fl_cosf(wa) == s_fs_cosf(wa)) continue;
      got++;
      for (unsigned j = 0; j < sizeof bws / sizeof bws[0]; j++) {
        float bw = bws[j];
        Stats st = {0};
        PAIR(s_res_l, (p.fc = fc, p.bw = bw), s_res_s, st);
        snprintf(par, sizeof par, "fc=%.9g bw=%g", fc, bw);
        sweep_add(&w, &st, 1, par);
        if (verbose) print_row("res*", par, &st);
      }
    }
    sweep_print("res*", &w);
  }
  /* the coefficients as inputs, one of them a step or two away (another libm within 2 steps) */
  {
    static const float bws[] = {1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000};
    for (int steps = 1; steps <= 2; steps++)
      for (int which = 0; which < 2; which++) {
        Sweep w = {0};
        for (int i = 0; i < 60; i++) {
          float fc = (float)(20.0 * pow(1000.0, i / 59.0));
          for (unsigned j = 0; j < sizeof bws / sizeof bws[0]; j++) {
            float bw = bws[j];
            float r = s_fs_expf(-(3.14159265358979323846f * bw) / SR);
            float c = s_fs_cosf((2.0f * 3.14159265358979323846f * fc) / SR);
            float r2 = r, c2 = c;
            for (int k = 0; k < steps; k++) { if (which == 0) c2 = nextafterf(c2, INFINITY); else r2 = nextafterf(r2, INFINITY); }
            float b0 = 1.0f - r, b1 = (2.0f * r) * c, b2 = r * r;
            float q0 = 1.0f - r2, q1 = (2.0f * r2) * c2, q2 = r2 * r2;
            Stats st = {0};
            PAIR(s_resc, (p.b0 = b0, p.b1 = b1, p.b2 = b2), s_resc, st);  /* warm: same both sides (0) */
            memset(&st, 0, sizeof st);
            for (int k_ = 0; k_ < STIM; k_++) {
              const float* cur = stim[k_];
              RUN(s_resc, (p.b0 = b0, p.b1 = b1, p.b2 = b2), out_l);
              RUN(s_resc, (p.b0 = q0, p.b1 = q1, p.b2 = q2), out_s);
              stats_add(&st, out_l, out_s);
            }
            snprintf(par, sizeof par, "fc=%g bw=%g", fc, bw);
            sweep_add(&w, &st, 1, par);
          }
        }
        char nm[16]; snprintf(nm, sizeof nm, "rc%c+%d", which ? 'r' : 'c', steps);
        sweep_print(nm, &w);
      }
  }
  {
    for (int steps = 1; steps <= 2; steps++) {
      Sweep wl = {0}, wh = {0};
      for (int i = 0; i < 300; i++) {
        float t = (float)(1e-4 * pow(1e5, i / 299.0));
        float a = s_fs_expf(-1.0f / (t * SR)), a2 = a;
        for (int k = 0; k < steps; k++) a2 = nextafterf(a2, INFINITY);
        Stats sl = {0}, sh = {0};
        for (int k_ = 0; k_ < STIM; k_++) {
          const float* cur = stim[k_];
          RUN(s_lpc, p.a = a, out_l); RUN(s_lpc, p.a = a2, out_s); stats_add(&sl, out_l, out_s);
          RUN(s_hpc, p.a = a, out_l); RUN(s_hpc, p.a = a2, out_s); stats_add(&sh, out_l, out_s);
        }
        snprintf(par, sizeof par, "t=%g", t);
        sweep_add(&wl, &sl, 1, par);
        sweep_add(&wh, &sh, 1, par);
        if (verbose && i % 30 == 0) { print_row("lpc", par, &sl); print_row("hpc", par, &sh); }
      }
      char nm[16];
      snprintf(nm, sizeof nm, "lpc+%d", steps); sweep_print(nm, &wl);
      snprintf(nm, sizeof nm, "hpc+%d", steps); sweep_print(nm, &wh);
    }
  }
  /* random interior points of the @param ranges of §17.3 (fc 20..20000, bw 1..2000), as `--flows` takes them */
  {
    Sweep w = {0};
    uint32_t x = 2024;
    for (int i = 0; i < 2000; i++) {
      x = x * 1664525u + 1013904223u; float fc = 20.0f + 19980.0f * (float)(x >> 8) / 16777216.0f;
      x = x * 1664525u + 1013904223u; float bw = 1.0f + 1999.0f * (float)(x >> 8) / 16777216.0f;
      float ra = -(3.14159265358979323846f * bw) / SR, wa = (2.0f * 3.14159265358979323846f * fc) / SR;
      int cd = s_fl_expf(ra) != s_fs_expf(ra) || s_fl_cosf(wa) != s_fs_cosf(wa);
      Stats st = {0};
      PAIR(s_res_l, (p.fc = fc, p.bw = bw), s_res_s, st);
      snprintf(par, sizeof par, "fc=%.9g bw=%.9g", fc, bw);
      sweep_add(&w, &st, cd, par);
    }
    sweep_print("res~", &w);
  }
  return 0;
}
