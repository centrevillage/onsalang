/* Copyright (c) 2026 centrevillage
 * SPDX-License-Identifier: MIT-0 */
#include <stdatomic.h>
#include <stdio.h>
#include <string.h>
#include "clap/entry.h"
#include "clap/factory/plugin-factory.h"
#include "clap/ext/audio-ports.h"
#include "clap/ext/latency.h"
#include "clap/ext/log.h"
#include "clap/ext/note-ports.h"
#include "clap/ext/params.h"
#include "clap/ext/state.h"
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

// S-1481: Split at fade end, discard rejected output and log each audio error once per activation on the main thread.
enum { ONSA__FAILED = 1, ONSA__DROPPED = 2 };
typedef struct { const char *activate, *process, *drop; } onsa__messages;
#define ONSA__MESSAGES(flow, id, name, vendor, version, category) \
  { id " failed to activate", id " failed to process audio and was reset", id " dropped input events" },
static const onsa__messages onsa__logs[] = { ONSA__PLUGINS(ONSA__MESSAGES) };

typedef struct onsa__clap {
  clap_plugin_t plugin;
  const clap_host_t* host;
  const onsa__flow* flow;
  onsa__instance inst;
  onsa__value* values;
  atomic_bool changed;
  const clap_host_log_t* log;
  const onsa__messages* messages;
  atomic_uint errors;
  unsigned reported; /* Main thread only. */
  void* params;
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
  // S-1469: only the main ports may share buffers during process.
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

static uint32_t CLAP_ABI onsa__notes_count(const clap_plugin_t* p, bool input) {
  const onsa__flow* f = onsa__self(p)->flow;
  if (!input) return f->output_kind == ONSA_EVENT_MIDI_MESSAGE;
  uint32_t n = 0;
  for (uint32_t i = 0; i < f->input_count; i++) n += f->inputs[i].kind == ONSA_EVENT_MIDI_MESSAGE;
  return n;
}
static bool CLAP_ABI onsa__notes_get(const clap_plugin_t* p, uint32_t index, bool input, clap_note_port_info_t* info) {
  if (index >= onsa__notes_count(p, input)) return false;
  const onsa__flow* f = onsa__self(p)->flow;
  const char* name = "out";
  info->id = index;
  info->preferred_dialect = CLAP_NOTE_DIALECT_MIDI;
  info->supported_dialects = CLAP_NOTE_DIALECT_MIDI;
  if (input) {
    info->supported_dialects |= CLAP_NOTE_DIALECT_CLAP;
    for (uint32_t i = 0; i < f->input_count; i++)
      if (f->inputs[i].kind == ONSA_EVENT_MIDI_MESSAGE && index-- == 0) { name = f->inputs[i].name; break; }
  }
  snprintf(info->name, sizeof info->name, "%s", name);
  return true;
}
static const clap_plugin_note_ports_t onsa__notes = { onsa__notes_count, onsa__notes_get };

static uint32_t CLAP_ABI onsa__latency_get(const clap_plugin_t* p) { return onsa__self(p)->latency; }
static const clap_plugin_latency_t onsa__latency = { onsa__latency_get };
static uint32_t CLAP_ABI onsa__tail_get(const clap_plugin_t* p) { (void)p; return INT32_MAX; }
static const clap_plugin_tail_t onsa__tail = { onsa__tail_get };

static uint32_t CLAP_ABI onsa__param_count(const clap_plugin_t* p) { return onsa__self(p)->flow->param_count; }
static uint32_t onsa__find(const onsa__flow* f, clap_id id) {
  for (uint32_t i = 0; i < f->param_count; i++) if (f->params[i].info->number == id) return i;
  return f->param_count;
}
static void onsa__param_name(char* dest, size_t size, const char* name) {
  size_t n = strlen(name);
  if (n >= size) {
    n = size - 1;
    while ((name[n] & 0xc0) == 0x80) n--;
  }
  memcpy(dest, name, n);
  dest[n] = 0;
}
static bool CLAP_ABI onsa__get_info(const clap_plugin_t* p, uint32_t i, clap_param_info_t* info) {
  const onsa__flow* f = onsa__self(p)->flow;
  if (i >= f->param_count) return false;
  const onsa__param* a = &f->params[i];
  const onsa__range r = onsa__bounds(a);
  *info = (clap_param_info_t){ .id = a->info->number, .flags = CLAP_PARAM_IS_AUTOMATABLE | CLAP_PARAM_IS_MODULATABLE };
  onsa__param_name(info->name, sizeof info->name, a->info->label);
  // SPEC-GAP(S-1621): truncate module at a UTF-8 boundary as for name.
  onsa__param_name(info->module, sizeof info->module, a->info->group);
  if (r.values) info->flags |= CLAP_PARAM_IS_STEPPED | CLAP_PARAM_IS_ENUM;
  else if (!r.log && r.step != 0 && trunc(r.min) == r.min && trunc(r.max) == r.max && trunc(r.step) == r.step)
    info->flags |= CLAP_PARAM_IS_STEPPED;
  info->min_value = onsa__to_host(a, onsa__snap(a, r.min));
  info->max_value = onsa__to_host(a, onsa__snap(a, r.max));
  info->default_value = onsa__to_host(a, onsa__snap(a, r.def));
  return true;
}
static bool CLAP_ABI onsa__get_value(const clap_plugin_t* p, clap_id id, double* value) {
  const onsa__clap* c = onsa__self(p);
  const uint32_t i = onsa__find(c->flow, id);
  if (i == c->flow->param_count) return false;
  *value = onsa__to_host(&c->flow->params[i], atomic_load(&c->values[i].value));
  return true;
}
static bool CLAP_ABI onsa__value_to_text(const clap_plugin_t* p, clap_id id, double x, char* buf, uint32_t size) {
  const onsa__flow* f = onsa__self(p)->flow;
  uint32_t i = onsa__find(f, id);
  return i < f->param_count && onsa__format(&f->params[i], x, buf, size);
}
static bool CLAP_ABI onsa__text_to_value(const clap_plugin_t* p, clap_id id, const char* text, double* x) {
  const onsa__flow* f = onsa__self(p)->flow;
  uint32_t i = onsa__find(f, id);
  return i < f->param_count && onsa__parse(&f->params[i], text, x);
}

/* Only the processing thread builds Params. Clear before reading so a
   concurrent write always reaches this interval or the next one. */
static void onsa__refresh(onsa__clap* c, onsa__call* call) {
  if (!atomic_exchange(&c->changed, false)) return;
  for (uint32_t i = 0; i < c->flow->param_count; i++) {
    const onsa__param* a = &c->flow->params[i];
    double x = atomic_load(&c->values[i].value);
    // Modulation is added in host units (octaves for log).
    if (c->values[i].mod != 0) x = onsa__from_host(a, onsa__to_host(a, x) + c->values[i].mod);
    onsa__write_param(c->params, a, x);
  }
  call->params = c->params;
}

static void CLAP_ABI onsa__reset(const clap_plugin_t* p);
static clap_process_status CLAP_ABI onsa__process(const clap_plugin_t* p, const clap_process_t* q);

static void onsa__notify(onsa__clap* c, unsigned error) {
  if (c->log && !(atomic_fetch_or(&c->errors, error) & error)) c->host->request_callback(c->host);
}

static void onsa__recover(onsa__clap* c) {
  onsa__notify(c, ONSA__FAILED);
  onsa__reset(&c->plugin);
}

static void onsa__invoke(onsa__call* call) {
  onsa__clap* c = call->context;
  onsa__refresh(c, call);
  if (call->flow->host_count) onsa__write_host(call, c->params);
  if (c->flow->process(c->inst.state, call)) {
    onsa__recover(c);
    return;
  }
  const clap_output_events_t* out = call->sink;
  for (uint32_t i = 0; i < call->written; i++) {
    uint32_t pos, v;
    c->flow->get(call->output, i, &pos, &v);
    if (v < 0x800000 || (v & 0xff008080)) continue;
    clap_event_midi_t e = {
      { sizeof e, call->pos + pos, CLAP_CORE_EVENT_SPACE_ID, CLAP_EVENT_MIDI, 0 },
      0, { (uint8_t)(v >> 16), (uint8_t)(v >> 8), (uint8_t)v }
    };
    out->try_push(out, &e.header);
  }
}

static onsa__host onsa__host_info(uint32_t time, const clap_event_transport_t* t) {
  onsa__host h = { .time = time };
  if (!t) return h;
  h.playing = t->flags & CLAP_TRANSPORT_IS_PLAYING;
  if (t->flags & CLAP_TRANSPORT_HAS_TEMPO) h.tempo = t->tempo;
  if (t->flags & CLAP_TRANSPORT_HAS_BEATS_TIMELINE) {
    h.has_beat = true;
    h.beat = (double)t->song_pos_beats / CLAP_BEATTIME_FACTOR;
    h.bar = (double)t->bar_start / CLAP_BEATTIME_FACTOR;
  }
  if (t->flags & CLAP_TRANSPORT_HAS_TIME_SIGNATURE) {
    h.num = t->tsig_num;
    h.den = t->tsig_denom;
  }
  return h;
}

static void onsa__advance(onsa__call* call, uint32_t time) {
  /* Finish earlier intervals before expanding a wildcard against the keys:
     a failure in one of them clears the table and restarts the fade. */
  while (call->pos < call->end) {
    uint32_t next = call->pos + onsa__span(call, call->end - call->pos);
    if (next > time) break;
    onsa__run(call, next);
  }
}

static void onsa__input_event(onsa__call* call, const clap_event_header_t* h) {
  if (h->space_id != CLAP_CORE_EVENT_SPACE_ID) return;
  onsa__advance(call, h->time);
  onsa__instance* s = call->inst;
  if (h->type == CLAP_EVENT_TRANSPORT) {
    if (call->transports) onsa__transport(call, onsa__host_info(h->time, (const clap_event_transport_t*)h));
  } else if (h->type == CLAP_EVENT_MIDI) {
    const clap_event_midi_t* m = (const clap_event_midi_t*)h;
    if (m->port_index < s->ports)
      onsa__midi(call, h->time, &s->keys[m->port_index], m->data[0], m->data[1], m->data[2]);
  } else if (h->type == CLAP_EVENT_NOTE_ON || h->type == CLAP_EVENT_NOTE_OFF || h->type == CLAP_EVENT_NOTE_CHOKE) {
    const clap_event_note_t* n = (const clap_event_note_t*)h;
    onsa__note(call, h->time, n->port_index, n->channel, n->key,
               h->type == CLAP_EVENT_NOTE_ON, h->type == CLAP_EVENT_NOTE_CHOKE ? 0 : n->velocity);
  }
}

static void onsa__events(onsa__clap* c, const clap_input_events_t* in, onsa__call* call) {
  const uint32_t n = in->size(in);
  /* Apply all changes at a frame before its notes, even when the notes
     alone fill the queue and force that frame to run immediately. */
  uint32_t first = 0;
  bool inputs = call && c->flow->input_count;
  bool hosts = call && c->flow->host_count;
  for (uint32_t j = 0; (hosts || c->flow->param_count) && j < n; j++) {
    const clap_event_header_t* h = in->get(in, j);
    if (h->space_id != CLAP_CORE_EVENT_SPACE_ID) continue;
    const bool mod = h->type == CLAP_EVENT_PARAM_MOD;
    const bool transport = hosts && h->type == CLAP_EVENT_TRANSPORT;
    if (!transport && !mod && h->type != CLAP_EVENT_PARAM_VALUE) continue;
    const clap_event_param_mod_t* m = (const clap_event_param_mod_t*)h;
    const clap_event_param_value_t* v = (const clap_event_param_value_t*)h;
    const uint32_t i = transport ? 0 : onsa__find(c->flow, mod ? m->param_id : v->param_id);
    if (!transport && i == c->flow->param_count) continue;
    while (inputs && first < j && in->get(in, first)->time < h->time)
      onsa__input_event(call, in->get(in, first++));
    if (transport) {
      onsa__advance(call, h->time);
      onsa__change_host(call, onsa__host_info(h->time, (const clap_event_transport_t*)h));
      continue;
    }
    if (call) onsa__run(call, h->time);
    if (mod) c->values[i].mod = m->amount;
    else atomic_store(&c->values[i].value, onsa__from_host(&c->flow->params[i], v->value));
    atomic_store(&c->changed, true);
  }
  while (inputs && first < n) onsa__input_event(call, in->get(in, first++));
}
static void CLAP_ABI onsa__flush(const clap_plugin_t* p, const clap_input_events_t* in, const clap_output_events_t* out) {
  (void)out;
  onsa__events(onsa__self(p), in, NULL);
}
static const clap_plugin_params_t onsa__params = {
  onsa__param_count, onsa__get_info, onsa__get_value, onsa__value_to_text, onsa__text_to_value, onsa__flush
};

static int64_t onsa__write(const void* ctx, const void* buf, uint64_t n) {
  return ((const clap_ostream_t*)ctx)->write(ctx, buf, n);
}
static int64_t onsa__read(const void* ctx, void* buf, uint64_t n) {
  return ((const clap_istream_t*)ctx)->read(ctx, buf, n);
}
static bool CLAP_ABI onsa__state_save(const clap_plugin_t* p, const clap_ostream_t* s) {
  const onsa__clap* c = onsa__self(p);
  return onsa__save(c->flow, c->values, p->desc->version, (onsa__output){ s, onsa__write });
}
static bool CLAP_ABI onsa__state_load(const clap_plugin_t* p, const clap_istream_t* s) {
  onsa__clap* c = onsa__self(p);
  onsa__input in = { .ctx = s, .read = onsa__read };
  if (!onsa__load(c->flow, c->values, &in)) return false;
  atomic_store(&c->changed, true);
  const clap_host_params_t* h = c->host->get_extension(c->host, CLAP_EXT_PARAMS);
  if (h) h->rescan(c->host, CLAP_PARAM_RESCAN_VALUES);
  return true;
}
static const clap_plugin_state_t onsa__state = { onsa__state_save, onsa__state_load };

static bool CLAP_ABI onsa__init(const clap_plugin_t* p) {
  onsa__clap* c = onsa__self(p);
  c->log = c->host->get_extension(c->host, CLAP_EXT_LOG);
  return true;
}
static void CLAP_ABI onsa__destroy(const clap_plugin_t* p) {
  onsa__clap* c = onsa__self(p);
  free(c->values);
  free(c->params);
  free(c);
}
static bool onsa__allocate_events(onsa__clap* c, uint32_t max) {
  const onsa__flow* f = c->flow;
  onsa__instance* s = &c->inst;
  s->capacity = max < 256 ? 256 : max > 4096 ? 4096 : max;
  if (f->input_count) {
    s->events = calloc(s->capacity, f->event_size);
    s->pending = calloc(s->capacity, sizeof *s->pending);
    if (!s->events || !s->pending) return false;
    s->ports = onsa__notes_count(&c->plugin, true);
    if (s->ports) {
      s->keys = calloc(s->ports, sizeof *s->keys);
      if (!s->keys) return false;
      uint32_t k = 0;
      for (uint32_t i = 0; i < f->input_count; i++)
        if (f->inputs[i].kind == ONSA_EVENT_MIDI_MESSAGE) s->keys[k++].input = i;
    }
  }
  if (f->out_size) {
    s->limit = max > 4096 ? 4096 : max;
    /* The public cap is uint32_t even for large upsampling factors. */
    uint32_t room = UINT32_MAX - s->capacity;
    if (f->per_frame && s->limit > room / f->per_frame) s->limit = room / f->per_frame;
    s->cap = s->capacity + f->per_frame * s->limit;
    s->output = calloc(s->cap, f->out_size);
    if (!s->output) return false;
  }
  return true;
}

static void onsa__initialized(onsa__clap* c) {
  c->inst.fade_pos = 0;
  c->inst.playing = false;
  for (uint32_t i = 0; i < c->inst.ports; i++) memset(c->inst.keys[i].held, 0, sizeof c->inst.keys[i].held);
  atomic_store(&c->changed, true);
}

/* While an activation has failed there is no state. A host may still call (REAPER 7.86 calls reset when it renders,
   S-1484), so these take the places of the two calls that need one: no check in a call that works. */
static void CLAP_ABI onsa__reset_nothing(const clap_plugin_t* p) { (void)p; }
static clap_process_status CLAP_ABI onsa__process_nothing(const clap_plugin_t* p, const clap_process_t* q) {
  onsa__clap* c = onsa__self(p);
  for (uint32_t i = 0; i < c->flow->out_ports; i++) {
    q->audio_outputs[i].constant_mask = 0;
    for (uint32_t ch = 0; ch < c->flow->out_port[i].channels; ch++)
      memset(q->audio_outputs[i].data32[ch], 0, q->frames_count * sizeof(float));
  }
  if (c->flow->param_count) onsa__events(c, q->in_events, NULL); /* The values wait for an activation that works. */
  return CLAP_PROCESS_CONTINUE;
}

static bool CLAP_ABI onsa__activate(const clap_plugin_t* p, double sample_rate, uint32_t min, uint32_t max) {
  onsa__clap* c = onsa__self(p);
  (void)min;
  if (!onsa__instance_start(&c->inst, c->flow, (float)sample_rate) || !onsa__allocate_events(c, max)) {
    onsa__instance_free(&c->inst);
    c->plugin.reset = onsa__reset_nothing;
    c->plugin.process = onsa__process_nothing;
    if (c->log) c->log->log(c->host, CLAP_LOG_ERROR, c->messages->activate);
    return false;
  }
  c->plugin.reset = onsa__reset;
  c->plugin.process = onsa__process;
  atomic_store(&c->errors, 0);
  c->inst.rate = sample_rate;
  c->reported = 0;
  onsa__initialized(c);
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
  onsa__initialized(c);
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
  const onsa__flow* f = c->flow;
  onsa__instance* s = &c->inst;
  onsa__call call = { .in = c->in, .out = c->out, .frames = q->frames_count };
  if (!f->params_size && !f->input_count && !f->out_size && s->fade_pos == s->fade_len) {
    if (call.frames && f->process(s->state, &call)) onsa__recover(c);
  } else if (q->frames_count) {
    call.flow = f;
    call.inst = s;
    call.context = c;
    call.invoke = onsa__invoke;
    call.sink = q->out_events;
    call.end = q->frames_count;
    call.events = s->events;
    call.output = s->output;
    call.cap = s->cap;
    call.transports = f->input_count - s->ports;
    if (f->host_count || call.transports) call.host = call.play = call.prior = onsa__host_info(0, q->transport);
    onsa__begin(&call);
    if (f->params_size || f->input_count) onsa__events(c, q->in_events, &call);
    onsa__run(&call, call.end);
    if (s->dropped) {
      onsa__notify(c, ONSA__DROPPED);
      s->dropped = false;
    }
  } else if (f->param_count) {
    onsa__events(c, q->in_events, NULL); /* No interval: the values wait for the next call. */
  }
  return CLAP_PROCESS_CONTINUE;
}
static const void* CLAP_ABI onsa__extension(const clap_plugin_t* p, const char* id) {
  if (strcmp(id, CLAP_EXT_STATE) == 0 && onsa__param_count(p)) return &onsa__state;
  if (strcmp(id, CLAP_EXT_PARAMS) == 0 && onsa__param_count(p)) return &onsa__params;
  if (strcmp(id, CLAP_EXT_AUDIO_PORTS) == 0) return &onsa__ports;
  if (strcmp(id, CLAP_EXT_NOTE_PORTS) == 0) return &onsa__notes;
  if (strcmp(id, CLAP_EXT_LATENCY) == 0) return &onsa__latency;
  if (strcmp(id, CLAP_EXT_TAIL) == 0) return &onsa__tail;
  return NULL;
}
static void CLAP_ABI onsa__main(const clap_plugin_t* p) {
  onsa__clap* c = onsa__self(p);
  unsigned pending = atomic_load(&c->errors) & ~c->reported;
  c->reported |= pending;
  if (pending & ONSA__FAILED) c->log->log(c->host, CLAP_LOG_ERROR, c->messages->process);
  if (pending & ONSA__DROPPED) c->log->log(c->host, CLAP_LOG_WARNING, c->messages->drop);
}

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
    c->messages = &onsa__logs[i];
    atomic_init(&c->errors, 0);
    c->in = (const float**)(c + 1);
    c->out = (float**)(c->in + flow->in_channels);
    atomic_init(&c->changed, true);
    if (flow->params_size) {
      if (flow->param_count) c->values = calloc(flow->param_count, sizeof *c->values);
      c->params = malloc(flow->params_size);
      if ((flow->param_count && !c->values) || !c->params) { onsa__destroy(&c->plugin); return NULL; }
      for (uint32_t j = 0; j < flow->param_count; j++) {
        const onsa__param* a = &flow->params[j];
        atomic_init(&c->values[j].value, onsa__snap(a, onsa__bounds(a).def));
      }
    }
    return &c->plugin;
  }
  return NULL;
}
static const clap_plugin_factory_t onsa__factory = { onsa__count, onsa__descriptor, onsa__create };

static bool CLAP_ABI onsa__entry_init(const char* path) { (void)path; return true; }
static void CLAP_ABI onsa__entry_deinit(void) {}
static const void* CLAP_ABI onsa__get_factory(const char* id) { return strcmp(id, CLAP_PLUGIN_FACTORY_ID) == 0 ? &onsa__factory : NULL; }
CLAP_EXPORT const clap_plugin_entry_t clap_entry = { CLAP_VERSION_INIT, onsa__entry_init, onsa__entry_deinit, onsa__get_factory };
