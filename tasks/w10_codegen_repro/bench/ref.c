/* repro.onsa と tract.onsa の flow を、同じ計算の順で普通に書いた C。比べる相手。
 * 浮動小数の演算の順は Onsa のソースと同じにしてあるので、-ffp-contract=off なら出力はビットで同じになる。 */
#include <math.h>
#include <stdint.h>
#include "ref.h"
#include "ref_table.h"

#define PI_F 3.1415927f

static inline float clampf(float x, float lo, float hi) { return fminf(fmaxf(x, lo), hi); }

/* ---- table_osc: 表を双一次補間で読む発振器 ---- */
static inline float read2(float u, float v) {
  uint32_t k = (uint32_t)u;
  if (k > REF_N - 2) k = REF_N - 2;
  uint32_t r = (uint32_t)v;
  if (r > REF_ROWS - 2) r = REF_ROWS - 2;
  float fu = u - (float)k;
  float fv = v - (float)r;
  uint32_t i0 = r * REF_N + k;
  uint32_t i1 = i0 + REF_N;
  float a = REF_TABLE[i0] * (1.0f - fu) + REF_TABLE[i0 + 1] * fu;
  float b = REF_TABLE[i1] * (1.0f - fu) + REF_TABLE[i1 + 1] * fu;
  return a * (1.0f - fv) + b * fv;
}

void ref_table_osc_init(ref_table_osc* s, float sr) { s->sr = sr; s->ph = 0.0f; }

void ref_table_osc_process(ref_table_osc* s, float freq, float morph, float* out, int n) {
  float inc = freq / s->sr;
  float v = clampf(morph, 0.0f, 1.0f) * (float)(REF_ROWS - 1);
  float ph = s->ph;
  for (int i = 0; i < n; i++) {
    out[i] = read2(ph * (float)(REF_N - 1), v);
    float p = ph + inc;
    ph = p >= 1.0f ? p - 1.0f : p;
  }
  s->ph = ph;
}

/* ---- res_bank: 並列の共振器 6 段を重みをかけて足す ---- */
void ref_res_bank_init(ref_res_bank* s, float sr) {
  for (int i = 0; i < REF_M; i++) {
    float w = 2.0f * PI_F * (500.0f + 1000.0f * (float)i) / sr;
    float r = 0.995f;
    s->sec[i].b0 = 1.0f - r;
    s->sec[i].a1 = -2.0f * r * cosf(w);
    s->sec[i].a2 = r * r;
    s->sec[i].y1 = 0.0f;
    s->sec[i].y2 = 0.0f;
  }
}

void ref_res_bank_process(ref_res_bank* s, float g, const float* x, float* out, int n) {
  float gains[REF_M] = { g, 1.0f, 1.0f, 1.0f, 1.0f, 1.0f };
  for (int j = 0; j < n; j++) {
    float sum = 0.0f;
    for (int i = 0; i < REF_M; i++) {
      ref_section* c = &s->sec[i];
      float y = c->b0 * x[j] - c->a1 * c->y1 - c->a2 * c->y2;
      c->y2 = c->y1;
      c->y1 = y;
      sum = sum + y * gains[i];
    }
    out[j] = sum;
  }
}

/* ---- cycle_osc: 周期ごとに波形を作り直す発振器 ---- */
static void make_cycle(ref_cycle* c, float shape, float gain) {
  c->gain = gain;
  for (uint32_t i = 0; i < REF_W; i++) {
    c->wave[i] = REF_TABLE[i] * (1.0f - shape) + REF_TABLE[(REF_ROWS - 1) * REF_N + i] * shape;
  }
}

void ref_cycle_osc_init(ref_cycle_osc* s, float sr) {
  s->sr = sr;
  s->t = 0.0f;
  s->g = 1.0f;
  make_cycle(&s->cyc, 0.0f, 1.0f);
}

void ref_cycle_osc_process(ref_cycle_osc* s, float freq, float shape, float* out, int n) {
  float inc = freq / s->sr;
  for (int j = 0; j < n; j++) {
    float x = s->t * (float)(REF_W - 1);
    uint32_t k = (uint32_t)x;
    if (k > REF_W - 2) k = REF_W - 2;
    float fx = x - (float)k;
    out[j] = s->cyc.gain * (s->cyc.wave[k] * (1.0f - fx) + s->cyc.wave[k + 1] * fx);
    float t_new = s->t + inc;
    if (t_new >= 1.0f) {
      s->t = t_new - 1.0f;
      make_cycle(&s->cyc, clampf(shape, 0.0f, 1.0f), s->g);
      s->g = 1.9f - s->g;
    } else {
      s->t = t_new;
    }
  }
}

/* ---- tuned: 縦続の共振器 3 段。つまみが変わったブロックの頭でだけ係数を作る ---- */
void ref_tuned_init(ref_tuned* s, float sr) {
  s->sr = sr;
  for (int i = 0; i < 3; i++) {
    s->last_freq[i] = 0.0f;
    s->last_bw[i] = 0.0f;
    s->res[i].b0 = s->res[i].a1 = s->res[i].a2 = 0.0f;
    s->res[i].y1 = s->res[i].y2 = 0.0f;
  }
}

void ref_tuned_process(ref_tuned* s, float f1, float f2, float f3, float bw, const float* x, float* out, int n) {
  const float freq[3] = { f1, f2, f3 };
  int changed = 0;
  for (int i = 0; i < 3; i++) {
    if (freq[i] != s->last_freq[i] || bw != s->last_bw[i]) changed = 1;
  }
  if (changed) {
    for (int i = 0; i < 3; i++) {
      float w = 2.0f * PI_F * freq[i] / s->sr;
      float r = expf(-PI_F * bw / s->sr);
      float a1 = -2.0f * r * cosf(w);
      float a2 = r * r;
      s->res[i].a1 = a1;
      s->res[i].a2 = a2;
      s->res[i].b0 = 1.0f + a1 + a2;
      s->last_freq[i] = freq[i];
      s->last_bw[i] = bw;
    }
  }
  for (int j = 0; j < n; j++) {
    float v = x[j];
    for (int i = 0; i < 3; i++) {
      ref_res* c = &s->res[i];
      float y = c->b0 * v - c->a1 * c->y1 - c->a2 * c->y2;
      c->y2 = c->y1;
      c->y1 = y;
      v = y;
    }
    out[j] = v;
  }
}

/* ---- tract.onsa: pipe は動く 2 要素だけ、pipe2 は二つの置き場所を交互に使う ---- */
void ref_pipe_process(ref_tube* s, const float* x, float* out, int n) {
  for (int i = 0; i < n; i++) {
    float r = s->l[0] + x[i];
    s->l[0] = s->r[0];
    out[i] = s->r[0] = r;
  }
}

static void tract_step2(ref_tube* out, const ref_tube* s, float x) {
  out->r[0] = (s->l[0] * 0.75f + x) * 0.999f;
  for (int i = 1; i < 44; i++) {
    float w = 0.125f * (s->r[i - 1] + s->l[i]);
    out->r[i] = (s->r[i - 1] - w) * 0.999f;
    out->l[i - 1] = (s->l[i] + w) * 0.999f;
  }
  out->l[43] = s->r[43] * -0.85f * 0.999f;
}

void ref_pipe2_process(ref_tube* s, const float* x, float* out, int n) {
  ref_tube mid;
  for (int i = 0; i < n; i++) {
    tract_step2(&mid, s, x[i]);
    tract_step2(s, &mid, x[i]);
    out[i] = (mid.r[43] + s->r[43]) * 0.5f;
  }
}

void ref_pipe1_process(ref_tube* s, const float* x, float* out, int n) {
  ref_tube next;
  for (int i = 0; i < n; i++) {
    tract_step2(&next, s, x[i]);
    *s = next; out[i] = s->r[43];
  }
}

/* pipe3: tract_step3 と同じ二度の走査（中間の配列 jr・jl に作ってから写す）。0 埋めと s の写しは持たない */
static void tract_step3(ref_tube* out, const ref_tube* s, float x) {
  float jr[45], jl[45];
  jr[0] = s->l[0] * 0.75f + x;
  jl[44] = s->r[43] * -0.85f;
  for (int i = 1; i < 44; i++) {
    float w = 0.125f * (s->r[i - 1] + s->l[i]);
    jr[i] = s->r[i - 1] - w;
    jl[i] = s->l[i] + w;
  }
  for (int i = 0; i < 44; i++) {
    out->r[i] = jr[i] * 0.999f;
    out->l[i] = jl[i + 1] * 0.999f;
  }
}

void ref_pipe3_process(ref_tube* s, const float* x, float* out, int n) {
  ref_tube mid;
  for (int i = 0; i < n; i++) {
    tract_step3(&mid, s, x[i]);
    tract_step3(s, &mid, x[i]);
    out[i] = (mid.r[43] + s->r[43]) * 0.5f;
  }
}
