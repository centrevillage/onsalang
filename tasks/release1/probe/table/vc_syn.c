#include <math.h>
#include "vc_syn.h"
typedef struct { float phase, step; } vc_voice;
typedef struct { float gain; } vc_voice_params;
static const onsa_port voice_out[] = { { "out", ONSA_SAMPLE_F32, 1 } };
static const onsa_param_info voice_params[] = { { "gain", "gain", 1u, 0, "", "", ONSA_PARAM_F32, { .f = { 0, 1, 0.5, 0.1, ONSA_PARAM_LINEAR } } } };
static const onsa_param_grid voice_grid[] = { { 0, 1, 10, 10 } };
/* 本物では onsa__param.h の内部の関数を呼ぶ。ここは linear だけの見本 */
double vc_voice_param_snap(uint32_t i, double x) {
  const onsa_param_info* a = &voice_params[i]; const onsa_param_grid* g = &voice_grid[i];
  x = x >= a->v.f.min ? (x <= a->v.f.max ? x : a->v.f.max) : a->v.f.min;
  if (g->inc != 0) { const double q = (x * g->scale - g->base) / g->inc, lo = floor(q); x = (g->base + fmin(g->last, lo + (q - lo >= 0.5)) * g->inc) / g->scale; }
  return (float)x;
}
double vc_voice_param_to_unit(uint32_t i, double x) {
  const double a = vc_voice_param_snap(i, voice_params[i].v.f.min), b = vc_voice_param_snap(i, voice_params[i].v.f.max);
  return a == b ? 0 : (x - a) / (b - a);
}
double vc_voice_param_from_unit(uint32_t i, double t, double current) {
  const onsa_param_info* p = &voice_params[i];
  const double a = vc_voice_param_snap(i, p->v.f.min), b = vc_voice_param_snap(i, p->v.f.max);
  if (!(t > 0)) return a;
  if (t >= 1) return b;
  if (t == vc_voice_param_to_unit(i, current)) return current;
  if (t == vc_voice_param_to_unit(i, vc_voice_param_snap(i, p->v.f.def))) return vc_voice_param_snap(i, p->v.f.def);
  return vc_voice_param_snap(i, a + t * (b - a));
}
double vc_voice_param_get(const void* p, uint32_t i) { (void)i; return ((const vc_voice_params*)p)->gain; }
void vc_voice_param_set(void* p, uint32_t i, double x) { ((vc_voice_params*)p)->gain = (float)vc_voice_param_snap(i, x); }
static int voice_init(void* p, void* b, const void* c, float sr) { vc_voice* s = p; (void)b; (void)c; s->phase = 0; s->step = 440.0f / sr; return 0; }
static void voice_reset(void* p) { ((vc_voice*)p)->phase = 0; }
static uint32_t zero(const void* p) { (void)p; return 0; }
static void voice_default(void* p) { ((vc_voice_params*)p)->gain = 0.5f; }
static int voice_process(void* p, const onsa_call* c) {
  vc_voice* s = p; const vc_voice_params* q = c->params;
  if (c->frames == 0) return 0;
  float* o = c->out[0];
  for (uint32_t i = 0; i < c->frames; i++) { o[i] = (s->phase - 0.5f) * (q ? q->gain : 1.0f); s->phase += s->step; if (s->phase >= 1) s->phase -= 1; }
  return 0;
}
const onsa_flow vc_voice_flow = { ONSA_ABI_VERSION, sizeof(onsa_flow), "vc_voice", "dsp.voice", sizeof(vc_voice), 4, 0, 1, 0, 1, sizeof(vc_voice_params), 4,
  0, 1, 0, voice_out, 1, 0, voice_params, voice_grid, 0, 0, 0, 0, 1, 0, ONSA_EVENT_NONE, 0, 0, 1, 0, voice_init, voice_reset, voice_process, zero, voice_default };
typedef struct { float buf[16000]; } vc_echo;
static int echo_init(void* p, void* b, const void* c, float sr) { (void)b; (void)c; (void)sr; for (int i = 0; i < 16000; i++) ((vc_echo*)p)->buf[i] = 0; return 0; }
static void echo_reset(void* p) { (void)p; }
static int echo_process(void* p, const onsa_call* c) { (void)p; (void)c; return 0; }
const onsa_flow vc_echo_flow = { ONSA_ABI_VERSION, sizeof(onsa_flow), "vc_echo", "dsp.echo", sizeof(vc_echo), 4, 0, 1, 0, 1, 0, 1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, ONSA_EVENT_NONE, 0, 0, 1, 0, echo_init, echo_reset, echo_process, zero, 0 };
