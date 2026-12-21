#include <stdio.h>
#include <string.h>
#include "clap/entry.h"
#include "clap/factory/plugin-factory.h"
#include "clap/ext/audio-ports.h"
#include "clap/ext/latency.h"
#include "clap/ext/tail.h"
#include "onsa__plugin.h"
#include "onsa__glue.h"

#define ONSA__FEATURES_INSTRUMENT CLAP_PLUGIN_FEATURE_INSTRUMENT
#define ONSA__FEATURES_EFFECT CLAP_PLUGIN_FEATURE_AUDIO_EFFECT
#define ONSA__FEATURES_NOTE_EFFECT CLAP_PLUGIN_FEATURE_NOTE_EFFECT

#define ONSA__DESC(flow, id, name, vendor, version, category) \
  { CLAP_VERSION_INIT, id, name, vendor, "", "", "", version, "", (const char* const[]){ ONSA__FEATURES_##category, NULL } },
static const clap_plugin_descriptor_t onsa__descs[] = { ONSA__PLUGINS(ONSA__DESC) };
#define ONSA__FLOW(flow, id, name, vendor, version, category) &flow,
static const onsa__flow* const onsa__flows[] = { ONSA__PLUGINS(ONSA__FLOW) };
enum { ONSA__PLUGIN_COUNT = sizeof(onsa__descs) / sizeof(onsa__descs[0]) };

typedef struct onsa__clap {
  clap_plugin_t plugin;
  const clap_host_t* host;
  const onsa__flow* flow;
  onsa__instance inst;
  uint32_t latency; /* Main thread only, retained across activations. */
  const float** in; /* Both pointer arrays live in the allocation after this instance. */
  float** out;
} onsa__clap;

static onsa__clap* onsa__self(const clap_plugin_t* p) { return (onsa__clap*)p->plugin_data; }

static uint32_t CLAP_ABI onsa__ports_count(const clap_plugin_t* p, bool is_input) {
  const onsa__flow* f = onsa__self(p)->flow;
  return is_input ? f->in_ports : f->out_ports;
}
static bool CLAP_ABI onsa__ports_get(const clap_plugin_t* p, uint32_t index, bool is_input, clap_audio_port_info_t* info) {
  const onsa__flow* f = onsa__self(p)->flow;
  if (index >= (is_input ? f->in_ports : f->out_ports)) return false;
  const onsa__port* port = is_input ? &f->in_port[index] : &f->out_port[index];
  // SPEC-GAP(S-1469): only the main ports may share buffers during process.
  const bool pair = index == 0 && f->in_ports && f->out_ports
                    && f->in_port[0].channels == f->out_port[0].channels;
  info->id = index;
  snprintf(info->name, sizeof info->name, "%s", port->name);
  info->flags = index == 0 ? CLAP_AUDIO_PORT_IS_MAIN : 0;
  info->channel_count = port->channels;
  info->port_type = port->channels == 2 ? CLAP_PORT_STEREO : CLAP_PORT_MONO;
  info->in_place_pair = pair ? 0 : CLAP_INVALID_ID;
  return true;
}
static const clap_plugin_audio_ports_t onsa__ports = { onsa__ports_count, onsa__ports_get };

static uint32_t CLAP_ABI onsa__latency_get(const clap_plugin_t* p) { return onsa__self(p)->latency; }
static const clap_plugin_latency_t onsa__latency = { onsa__latency_get };
static uint32_t CLAP_ABI onsa__tail_get(const clap_plugin_t* p) { (void)p; return INT32_MAX; }
static const clap_plugin_tail_t onsa__tail = { onsa__tail_get };

static bool CLAP_ABI onsa__init(const clap_plugin_t* p) { (void)p; return true; }
static void CLAP_ABI onsa__destroy(const clap_plugin_t* p) { free(onsa__self(p)); }
static bool CLAP_ABI onsa__activate(const clap_plugin_t* p, double sample_rate, uint32_t min, uint32_t max) {
  onsa__clap* c = onsa__self(p);
  (void)min; (void)max;
  if (!onsa__instance_start(&c->inst, c->flow, (float)sample_rate)) return false;
  const uint32_t latency = c->flow->latency(c->inst.state);
  if (latency != c->latency) {
    c->latency = latency;
    const clap_host_latency_t* h = (const clap_host_latency_t*)c->host->get_extension(c->host, CLAP_EXT_LATENCY);
    if (h != NULL) h->changed(c->host);
  }
  return true;
}
static void CLAP_ABI onsa__deactivate(const clap_plugin_t* p) { onsa__instance_free(&onsa__self(p)->inst); }

/* Only the audio thread touches the active flow state and channel pointers. */
static bool CLAP_ABI onsa__start(const clap_plugin_t* p) { (void)p; return true; }
static void CLAP_ABI onsa__stop(const clap_plugin_t* p) { (void)p; }
static void CLAP_ABI onsa__reset(const clap_plugin_t* p) {
  onsa__clap* c = onsa__self(p);
  c->flow->reset(c->inst.state);
}
static clap_process_status CLAP_ABI onsa__process(const clap_plugin_t* p, const clap_process_t* q) {
  onsa__clap* c = onsa__self(p);
  uint32_t k = 0;
  for (uint32_t i = 0; i < c->flow->in_ports; i++)
    for (uint32_t ch = 0; ch < c->flow->in_port[i].channels; ch++) c->in[k++] = q->audio_inputs[i].data32[ch];
  k = 0;
  for (uint32_t i = 0; i < c->flow->out_ports; i++) {
    q->audio_outputs[i].constant_mask = 0;
    for (uint32_t ch = 0; ch < c->flow->out_port[i].channels; ch++) c->out[k++] = q->audio_outputs[i].data32[ch];
  }
  const onsa__call call = { c->in, c->out, q->frames_count };
  c->flow->process(c->inst.state, &call);
  return CLAP_PROCESS_CONTINUE;
}
static const void* CLAP_ABI onsa__extension(const clap_plugin_t* p, const char* id) {
  (void)p;
  if (strcmp(id, CLAP_EXT_AUDIO_PORTS) == 0) return &onsa__ports;
  if (strcmp(id, CLAP_EXT_LATENCY) == 0) return &onsa__latency;
  if (strcmp(id, CLAP_EXT_TAIL) == 0) return &onsa__tail;
  return NULL;
}
static void CLAP_ABI onsa__main(const clap_plugin_t* p) { (void)p; }

/* Concurrent factory calls share only immutable tables. */
static uint32_t CLAP_ABI onsa__count(const clap_plugin_factory_t* f) { (void)f; return ONSA__PLUGIN_COUNT; }
static const clap_plugin_descriptor_t* CLAP_ABI onsa__descriptor(const clap_plugin_factory_t* f, uint32_t i) {
  (void)f;
  return i < ONSA__PLUGIN_COUNT ? &onsa__descs[i] : NULL;
}
static const clap_plugin_t* CLAP_ABI onsa__create(const clap_plugin_factory_t* f, const clap_host_t* host, const char* id) {
  (void)f;
  if (!clap_version_is_compatible(host->clap_version)) return NULL;
  for (uint32_t i = 0; i < ONSA__PLUGIN_COUNT; i++) {
    if (strcmp(id, onsa__descs[i].id) != 0) continue;
    const onsa__flow* flow = onsa__flows[i];
    onsa__clap* c = (onsa__clap*)calloc(1, sizeof *c + (flow->in_channels + flow->out_channels) * sizeof(float*));
    if (c == NULL) return NULL;
    c->plugin = (clap_plugin_t){ &onsa__descs[i], c, onsa__init, onsa__destroy, onsa__activate, onsa__deactivate,
      onsa__start, onsa__stop, onsa__reset, onsa__process, onsa__extension, onsa__main };
    c->host = host;
    c->flow = flow;
    c->in = (const float**)(c + 1);
    c->out = (float**)(c->in + flow->in_channels);
    return &c->plugin;
  }
  return NULL;
}
static const clap_plugin_factory_t onsa__factory = { onsa__count, onsa__descriptor, onsa__create };

static bool CLAP_ABI onsa__entry_init(const char* path) { (void)path; return true; }
static void CLAP_ABI onsa__entry_deinit(void) {}
static const void* CLAP_ABI onsa__get_factory(const char* id) { return strcmp(id, CLAP_PLUGIN_FACTORY_ID) == 0 ? &onsa__factory : NULL; }
CLAP_EXPORT const clap_plugin_entry_t clap_entry = { CLAP_VERSION_INIT, onsa__entry_init, onsa__entry_deinit, onsa__get_factory };
