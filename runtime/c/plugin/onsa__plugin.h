#ifndef ONSA__PLUGIN_H
#define ONSA__PLUGIN_H
#include <math.h>
#include <stdlib.h>
#include "onsa.h"

typedef struct onsa__port { const char* name; uint32_t channels; } onsa__port;

typedef struct onsa__param {
  const onsa_param_info* info;
  double base, inc, scale, last;
} onsa__param;

typedef struct onsa__range {
  double min, max, def, step;
  bool log;
} onsa__range;

static onsa__range onsa__bounds(const onsa__param* p) {
  const onsa_param_info* a = p->info;
  if (a->kind == ONSA_PARAM_BOOL) return (onsa__range){ 0, 1, a->v.b.def, 1, false };
  if (a->kind == ONSA_PARAM_F32 || a->kind == ONSA_PARAM_F64)
    return (onsa__range){ a->v.f.min, a->v.f.max, a->v.f.def, a->v.f.step, a->v.f.scale == ONSA_PARAM_LOG };
  return (onsa__range){ a->v.i.min, a->v.i.max, a->v.i.def, a->v.i.step, a->v.i.scale == ONSA_PARAM_LOG };
}

// SPEC-GAP(S-1479): Snap in double, store the snapped value and report the last step for an off-grid max.
static double onsa__snap(const onsa__param* p, double x) {
  const onsa__range r = onsa__bounds(p);
  x = x >= r.min ? (x <= r.max ? x : r.max) : r.min;
  if (p->inc != 0) {
    const double scaled = x * p->scale, width = scaled - p->base;
    const double q = isfinite(width) ? width / p->inc : scaled / p->inc - p->base / p->inc;
    const double k = fmin(p->last, floor(q + 0.5));
    /* If even the index overflows, the step is below the resolution of x. */
    if (isfinite(k)) x = fma(k, p->inc, p->base) / p->scale;
    x = fmin(r.max, fmax(r.min, x));
  }
  return p->info->kind == ONSA_PARAM_F32 ? (float)x : x;
}

static double onsa__to_host(const onsa__param* p, double x) {
  return onsa__bounds(p).log ? log2(x) : x;
}
static double onsa__from_host(const onsa__param* p, double x) {
  return onsa__snap(p, onsa__bounds(p).log ? exp2(x) : x);
}

static void onsa__write_param(void* params, const onsa__param* p, double x) {
  void* field = (unsigned char*)params + p->info->offset;
  switch (p->info->kind) {
    case ONSA_PARAM_F32: *(float*)field = (float)x; break;
    case ONSA_PARAM_F64: *(double*)field = x; break;
    case ONSA_PARAM_I8: *(int8_t*)field = (int8_t)x; break;
    case ONSA_PARAM_I16: *(int16_t*)field = (int16_t)x; break;
    case ONSA_PARAM_I32: *(int32_t*)field = (int32_t)x; break;
    case ONSA_PARAM_U8: *(uint8_t*)field = (uint8_t)x; break;
    case ONSA_PARAM_U16: *(uint16_t*)field = (uint16_t)x; break;
    case ONSA_PARAM_U32: *(uint32_t*)field = (uint32_t)x; break;
    case ONSA_PARAM_BOOL: *(bool*)field = (bool)x; break;
  }
}

/* The host owns the buffers for one process call. */
typedef struct onsa__call {
  const float** in;
  float** out;
  uint32_t frames, pos;
  const void* params;
} onsa__call;

typedef struct onsa__flow {
  size_t size, bulk_size;
  uint32_t in_ports, out_ports;
  uint32_t in_channels, out_channels;
  const onsa__port* in_port;
  const onsa__port* out_port;
  uint32_t param_count;
  const onsa__param* params;
  size_t params_size;
  int (*init)(void* s, void* bulk, float sample_rate);
  void (*reset)(void* s);
  int (*process)(void* s, const onsa__call* c);
  uint32_t (*latency)(const void* s);
} onsa__flow;

/* Run [pos, end), consuming the supplied parameters once. */
static void onsa__run(const onsa__flow* f, void* state, onsa__call* c, uint32_t end) {
  if (end == c->pos) return;
  c->frames = end - c->pos;
  f->process(state, c);
  c->params = NULL;
  c->pos = end;
  for (uint32_t i = 0; i < f->in_channels; i++) c->in[i] += c->frames;
  for (uint32_t i = 0; i < f->out_channels; i++) c->out[i] += c->frames;
}

/* The main thread allocates both regions at activation and frees them at deactivation. */
typedef struct onsa__instance { void* state; void* bulk; } onsa__instance;

static void onsa__instance_free(onsa__instance* i) {
  free(i->state);
  free(i->bulk);
  i->state = i->bulk = NULL;
}

static bool onsa__instance_start(onsa__instance* i, const onsa__flow* f, float sample_rate) {
  i->state = malloc(f->size);
  i->bulk = f->bulk_size != 0 ? malloc(f->bulk_size) : NULL;
  if (i->state != NULL && (i->bulk != NULL || f->bulk_size == 0)
      && f->init(i->state, i->bulk, sample_rate) == 0) return true;
  // SPEC-GAP(S-1465): failed init ends the lifetime of both regions and fails activation.
  onsa__instance_free(i);
  return false;
}
#endif
