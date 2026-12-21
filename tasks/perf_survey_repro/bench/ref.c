/* survey.onsa の各 flow と同じ値を出す手書きの C。
 * 書き方: 状態は構造体、process の頭で係数を作り、サンプルの輪では状態を局所変数に読んで回し、終わりに書き戻す。
 * 輪のバッファの折り返しは if か &。添字と溢れの検査は無い。param の値から作る数は param の段で 1 回作る。
 * 浮動小数の演算の順は生成 C と同じで、出力はビットで一致する（bench.c が確かめる）。 */
#include <math.h>
#include <string.h>
#include "ref.h"

#define TAU 6.2831855f

void ref_ring_init(ref_ring* s, float sr) { memset(s, 0, sizeof *s); (void)sr; }
void ref_ring_process(ref_ring* s, const float* in, float* out, uint32_t n) {
  uint32_t w = s->w;
  for (uint32_t i = 0; i < n; i++) {
    s->buf[w] = in[i];
    w = (w + 1) & 4095u;
    out[i] = s->buf[(w - 1000) & 4095u];
  }
  s->w = w;
}

void ref_down_init(ref_down* s, float sr) { memset(s, 0, sizeof *s); s->sr = sr; }
void ref_down_process(ref_down* s, const survey_down_params* p, const float* in, float* out, uint32_t n) {
  float nfc = -TAU * p->fc, sr = s->sr;
  float a = s->a, y = s->y, ph = s->ph;
  uint32_t tick = s->tick;
  for (uint32_t i = 0; i < n; i++) {
    if ((tick & 31u) == 0) {
      a = expf(nfc * (1.0f + 0.5f * sinf(TAU * ph)) / sr);
      ph = ph >= 0.99f ? 0.0f : ph + 0.01f;
    }
    float x = in[i];
    y = x + a * (y - x);
    out[i] = y;
    tick++;
  }
  s->a = a; s->y = y; s->ph = ph; s->tick = tick;
}

#define VD_L 48001u
void ref_vd_init(ref_vd* s, float sr) { memset(s, 0, sizeof *s); (void)sr; }
void ref_vd_process(ref_vd* s, const survey_vd_params* p, const float* in, float* out, uint32_t n) {
  float d = p->d;
  float dc = d >= 1.0f ? (d <= 48000.0f ? d : 48000.0f) : 1.0f;
  uint32_t k = (uint32_t)dc;
  float f = dc - (float)k;
  uint32_t w = s->w;
  for (uint32_t i = 0; i < n; i++) {
    uint32_t r = w >= k ? w - k : w + VD_L - k;
    uint32_t r1 = r == 0 ? VD_L - 1 : r - 1;
    out[i] = (1.0f - f) * s->buf[r] + f * s->buf[r1];
    s->buf[w] = in[i];
    w = w + 1 == VD_L ? 0 : w + 1;
  }
  s->w = w;
}

void ref_hold_init(ref_hold* s, float sr) { memset(s, 0, sizeof *s); (void)sr; }
void ref_hold_process(ref_hold* s, const survey_hold_params* p, const float* in, float* out, uint32_t n) {
  uint32_t len = p->len, c = s->n;
  float v = s->v;
  for (uint32_t i = 0; i < n; i++) {
    if (c == 0) v = in[i];
    c = c + 1 >= len ? 0 : c + 1;
    out[i] = v;
  }
  s->n = c; s->v = v;
}

void ref_clip_init(ref_clip* s, float sr) { (void)s; (void)sr; }
void ref_clip_process(ref_clip* s, const survey_clip_params* p, const float* in, float* out, uint32_t n) {
  (void)s;
  float g = p->g;
  for (uint32_t i = 0; i < n; i++) out[i] = fminf(fmaxf(g * in[i], -1.0f), 1.0f);
}

void ref_pargate_init(ref_pargate* s, float sr) {
  memset(s, 0, sizeof *s); s->sr = sr;
  for (int v = 0; v < 8; v++) { s->th[v] = (float)v * 0.125f; s->e[v] = 1.0f; }
}
void ref_pargate_process(ref_pargate* s, const survey_pargate_params* p, const float* in, float* out, uint32_t n) {
  float inc[8];
  for (int v = 0; v < 8; v++) inc[v] = p->f0 * (float)(v + 1) / s->sr;
  for (uint32_t i = 0; i < n; i++) {
    float g = in[i], acc = 0.0f;
    for (int v = 0; v < 8; v++) {
      bool on = g > s->th[v];
      if (on) {
        float ph = s->ph[v];
        float x = 2.0f * ph - 1.0f;
        s->y[v] = x + 0.6f * (s->y[v] - x);
        float q = ph + inc[v];
        s->ph[v] = q >= 1.0f ? q - 1.0f : q;
      }
      if (on && !s->was[v]) s->e[v] = 1.0f;
      float e = s->e[v];
      s->e[v] = e * 0.9999f;
      s->was[v] = on;
      float o = on ? s->y[v] * e : 0.0f;
      acc = v == 0 ? o : acc + o;
    }
    out[i] = acc;
  }
}

void ref_pardup_init(ref_pardup* s, float sr) {
  memset(s, 0, sizeof *s); s->sr = sr;
  for (int v = 0; v < 8; v++) s->g[v] = 1.0f / (float)(v + 1);
}
void ref_pardup_process(ref_pardup* s, const survey_pardup_params* p, const float* in, float* out, uint32_t n) {
  float a = expf(-TAU * p->fc / s->sr); /* 声によらないので 1 回 */
  for (uint32_t i = 0; i < n; i++) {
    float x = in[i], acc = 0.0f;
    for (int v = 0; v < 8; v++) {
      s->y[v] = x + a * (s->y[v] - x);
      float o = s->y[v] * s->g[v];
      acc = v == 0 ? o : acc + o;
    }
    out[i] = acc;
  }
}

void ref_gain_init(ref_gain* s, float sr) { (void)s; (void)sr; }
void ref_gain_process(ref_gain* s, const survey_gain_params* p, const float* in, float* out, uint32_t n) {
  (void)s;
  float g = p->g;
  for (uint32_t i = 0; i < n; i++) out[i] = in[i] * g;
}