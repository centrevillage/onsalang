#ifndef ONSA__PLUGIN_H
#define ONSA__PLUGIN_H
#include <stdlib.h>
#include "onsa.h"

typedef struct onsa__port { const char* name; uint32_t channels; } onsa__port;

/* The host owns the buffers for one process call. */
typedef struct onsa__call {
  const float* const* in;
  float* const* out;
  uint32_t frames;
} onsa__call;

typedef struct onsa__flow {
  size_t size, bulk_size;
  uint32_t in_ports, out_ports;
  uint32_t in_channels, out_channels;
  const onsa__port* in_port;
  const onsa__port* out_port;
  int (*init)(void* s, void* bulk, float sample_rate);
  void (*reset)(void* s);
  int (*process)(void* s, const onsa__call* c);
  uint32_t (*latency)(const void* s);
} onsa__flow;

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
