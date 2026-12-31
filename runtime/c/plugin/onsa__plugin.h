/* Copyright (c) 2026 centrevillage
 * SPDX-License-Identifier: MIT-0 */
#ifndef ONSA__PLUGIN_H
#define ONSA__PLUGIN_H
#include <math.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "onsa.h"

typedef struct onsa__port { const char* name; uint32_t channels; } onsa__port;

typedef struct onsa__param {
  const onsa_param_info* info;
  double base, inc, scale, last;
} onsa__param;

typedef struct onsa__range {
  double min, max, def, step;
  bool log;
  const onsa_enum_value* values;
} onsa__range;

static onsa__range onsa__bounds(const onsa__param* p) {
  const onsa_param_info* a = p->info;
  if (a->kind == ONSA_PARAM_BOOL) return (onsa__range){ 0, 1, a->v.b.def, 1, false, NULL };
  if (a->kind == ONSA_PARAM_F32 || a->kind == ONSA_PARAM_F64)
    return (onsa__range){ a->v.f.min, a->v.f.max, a->v.f.def, a->v.f.step, a->v.f.scale == ONSA_PARAM_LOG, NULL };
  return (onsa__range){ a->v.i.min, a->v.i.max, a->v.i.def, a->v.i.step, a->v.i.scale == ONSA_PARAM_LOG, a->v.i.values };
}

// S-1479: Snap in double, store the snapped value and report the last step for an off-grid max.
static double onsa__snap(const onsa__param* p, double x) {
  const onsa__range r = onsa__bounds(p);
  if (r.values) {
    /* §11.7: IDs are consecutive from zero. Round before testing membership. */
    if (!isfinite(x)) return r.def;
    const double lower = floor(x);
    const double id = lower + (x - lower >= 0.5);
    return id >= r.min && id <= r.max ? id : r.def;
  }
  x = x >= r.min ? (x <= r.max ? x : r.max) : r.min;
  if (p->inc != 0) {
    const double scaled = x * p->scale, width = scaled - p->base;
    const double q = isfinite(width) ? width / p->inc : scaled / p->inc - p->base / p->inc;
    const double lower = floor(q);
    const double k = fmin(p->last, lower + (q - lower >= 0.5));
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

typedef struct onsa__event { uint32_t time, input, value; } onsa__event;
typedef struct onsa__keys { uint32_t input; uint16_t held[128]; } onsa__keys;
typedef struct {
  double tempo, beat, bar;
  uint16_t num, den;
  uint32_t time;
  bool playing, has_beat;
} onsa__host;

typedef struct onsa__instance {
  double rate;
  void *state, *bulk, *events, *output;
  onsa__event* pending;
  onsa__keys* keys;
  float* fade;
  const float** faded;
  uint32_t fade_len, fade_pos;
  uint32_t ports, capacity, limit, cap;
  bool playing, dropped;
} onsa__instance;

/* The host owns the buffers for one process call. */
typedef struct onsa__call {
  const float** in;
  float** out;
  uint32_t frames, pos;
  onsa__host host;
  const void* params;
  const struct onsa__flow* flow;
  onsa__instance* inst;
  void *events, *output;
  uint32_t len, cap, written, end, count;
  uint32_t moves, moved; /* The moves of a full queue counted, and the frame the last one moves to. */
  onsa__host play, prior; /* Input cursor: latest transport and the one before its frame. */
  uint32_t transports, head; /* Number of transport inputs, and how many are reserved at position zero. */
  void (*invoke)(struct onsa__call*);
  void* context;
  const void* sink;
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
  uint32_t input_count;
  const onsa_event_in_info* inputs;
  size_t event_size;
  void (*put)(void*, uint32_t, uint32_t, uint32_t, uint32_t);
  size_t out_size;
  void (*get)(const void*, uint32_t, uint32_t*, uint32_t*);
  uint32_t output_kind, per_frame;
  uint32_t host_count;
  const onsa_host_info* hosts;
  int (*init)(void* s, void* bulk, float sample_rate);
  void (*reset)(void* s);
  int (*process)(void* s, onsa__call* c);
  uint32_t (*latency)(const void* s);
} onsa__flow;

static bool onsa__has_beat(const onsa__host* h) {
  return h->has_beat && isfinite(h->beat);
}

/* §14.3. A missing field arrives as zero. Keep the host's values across cuts. */
static double onsa__host_value(const onsa__host* h, uint32_t kind) {
  switch (kind) {
    case ONSA_HOST_TEMPO: return isfinite(h->tempo) && h->tempo > 0 ? h->tempo : 120;
    case ONSA_HOST_BAR_START: return isfinite(h->bar) ? h->bar : 0;
    case ONSA_HOST_SIG_NUM: return h->num ? h->num : 4;
    case ONSA_HOST_SIG_DEN: return h->den ? h->den : 4;
  }
  return onsa__has_beat(h) ? h->beat : 0;
}

static void onsa__write_host(onsa__call* c, void* params) {
  for (uint32_t i = 0; i < c->flow->host_count; i++) {
    const onsa_host_info* a = &c->flow->hosts[i];
    void* field = (unsigned char*)params + a->offset;
    double x = onsa__host_value(&c->host, a->kind);
    /* The first refresh already supplies params. Do not read unwritten fields. */
    if (a->kind == ONSA_HOST_SIG_NUM || a->kind == ONSA_HOST_SIG_DEN) {
      if (!c->params && *(uint16_t*)field != x) c->params = params;
      *(uint16_t*)field = (uint16_t)x;
    } else {
      if (!c->params && *(double*)field != x) c->params = params;
      *(double*)field = x;
    }
  }
}

/* tools §5. Keep every integer digit (up to 309 for binary64). */
// S-1480: Round ties away from zero. Bool has no unit and a short buffer fails.
static char* onsa__decimal(double x, char* buf, size_t size) {
  const double a = fabs(x);
  if (a >= 0x1p53) {
    snprintf(buf, size, "%.0f", x);
    return buf;
  }
  char* end = buf + size - 1;
  unsigned scale = 1, places = 0;
  while (places < 9 && a * scale < 10000) { scale *= 10; places++; }
  uint64_t m = (uint64_t)(a * scale);
  /* A rounded product can land on a half. Compare against the exact midpoint. */
  if (a < 0x1p52 && fma(a, scale, -((double)m + 0.5)) >= 0) m++;
  const bool neg = x < 0 && m;
  char* s = end;
  *end = 0;
  while (places && m % 10 == 0) { places--; m /= 10; }
  for (unsigned i = 0; i < places; i++, m /= 10) *--s = (char)('0' + m % 10);
  if (places) *--s = '.';
  do { *--s = (char)('0' + m % 10); m /= 10; } while (m);
  if (neg) *--s = '-';
  return s;
}

static bool onsa__format(const onsa__param* p, double host, char* buf, size_t size) {
  const double x = onsa__from_host(p, host);
  const bool b = p->info->kind == ONSA_PARAM_BOOL;
  char tmp[312];
  const onsa_enum_value* values = onsa__bounds(p).values;
  const char* num;
  if (values) num = values[(uint32_t)x].label;
  else num = b ? (x ? "On" : "Off") : onsa__decimal(x, tmp, sizeof tmp);
  const char* unit = b ? "" : p->info->unit;
  size_t n = strlen(num), u = strlen(unit);
  if (size <= u || size - u <= n + (u != 0)) return false;
  memcpy(buf, num, n);
  if (u) buf[n++] = ' ';
  memcpy(buf + n, unit, u + 1);
  return true;
}

static bool onsa__digit(int c) { return c >= '0' && c <= '9'; }
static int onsa__lower(int c) { return c >= 'A' && c <= 'Z' ? c + 32 : c; }
static const char* onsa__spaces(const char* s) { return s + strspn(s, " \t"); }
static bool onsa__same(const char* s, const char* word) {
  while (*word) if (onsa__lower(*s++) != onsa__lower(*word++)) return false;
  return !*onsa__spaces(s);
}

/* Keep the first 18 significant digits. Only excess integer digits increase the scale. */
static double onsa__number(const char* s, const char* point, const char* end) {
  uint64_t m = 0;
  int e = 0;
  for (; s < end; s++) {
    if (s == point) continue;
    if (m < UINT64_C(100000000000000000)) {
      m = m * 10 + (*s - '0');
      if (s > point && --e < -326) return 0;
    } else if (s < point && ++e > 308) return INFINITY;
  }
  double scale = 1;
  for (int i = 0; i < abs(e); i++) scale *= 10;
  return e < 0 ? (double)m / scale : (double)m * scale;
}

static bool onsa__parse(const onsa__param* p, const char* text, double* host) {
  const char* s = onsa__spaces(text);
  const onsa_enum_value* v = onsa__bounds(p).values;
  double x;
  if (v) {
    while (v->label && !onsa__same(s, v->label)) v++;
    if (!v->label) return false;
    x = v->id;
  } else if (p->info->kind == ONSA_PARAM_BOOL) {
    x = onsa__same(s, "on") || onsa__same(s, "1");
    if (!x && !onsa__same(s, "off") && !onsa__same(s, "0")) return false;
  } else {
    bool neg = *s == '-';
    s += neg || *s == '+';
    const char* point = s;
    while (onsa__digit(*point)) point++;
    const char* end = point + (*point == '.');
    if (s == point && !onsa__digit(*end)) return false;
    while (onsa__digit(*end)) end++;
    const char* unit = onsa__spaces(end);
    if (*unit && !onsa__same(unit, onsa__spaces(p->info->unit))) return false;
    x = onsa__number(s, point, end);
    if (neg) x = -x;
  }
  *host = onsa__to_host(p, onsa__snap(p, x));
  return true;
}

/* §14.3. Only value is shared with the main thread. */
typedef struct { _Atomic double value; double mod; } onsa__value;
typedef struct {
  const void* ctx;
  int64_t (*write)(const void*, const void*, uint64_t);
} onsa__output;
typedef struct {
  const void* ctx;
  int64_t (*read)(const void*, void*, uint64_t);
  unsigned char buf[512];
  int64_t pos, n;
} onsa__input;

static const char onsa__header[] = "onsa-state 1 ";
static const char onsa__hex[] = "0123456789abcdef";

static bool onsa__put(onsa__output out, const char* s) {
  size_t left = strlen(s);
  while (left) {
    int64_t n = out.write(out.ctx, s, left);
    if (n <= 0) return false;
    s += n;
    left -= n;
  }
  return true;
}

static bool onsa__save(const onsa__flow* f, const onsa__value* values, const char* version, onsa__output out) {
  if (!onsa__put(out, onsa__header) || !onsa__put(out, version) || !onsa__put(out, "\n")) return false;
  for (uint32_t i = 0; i < f->param_count; i++) {
    const onsa_param_info* a = f->params[i].info;
    double x = atomic_load(&values[i].value);
    char buf[19] = "0x";
    const char* s = buf;
    if (a->kind == ONSA_PARAM_F32 || a->kind == ONSA_PARAM_F64) {
      uint64_t bits;
      int n = a->kind == ONSA_PARAM_F32 ? 8 : 16;
      if (n == 8) {
        float v = (float)x;
        uint32_t u;
        memcpy(&u, &v, sizeof u);
        bits = u;
      } else memcpy(&bits, &x, sizeof bits);
      while (n) { buf[1 + n--] = onsa__hex[bits & 15]; bits >>= 4; }
    } else if (a->kind == ONSA_PARAM_BOOL) s = x ? "true" : "false";
    else s = onsa__decimal(x, buf, sizeof buf);
    if (!onsa__put(out, a->id) || !onsa__put(out, " = ") || !onsa__put(out, s) || !onsa__put(out, "\n")) return false;
  }
  return onsa__put(out, "end\n");
}

static int onsa__next(onsa__input* in) {
  if (in->pos == in->n) {
    in->pos = 0;
    in->n = in->read(in->ctx, in->buf, sizeof in->buf);
    if (in->n <= 0) return -1;
  }
  return in->buf[in->pos++];
}

static bool onsa__state_value(const char* s, uint32_t kind, double* x) {
  if (!strncmp(s, "0x", 2)) {
    size_t n = strlen(s + 2);
    if (n != 8 && n != 16) return false;
    uint64_t bits = 0;
    for (s += 2; *s; s++) {
      const char* h = strchr(onsa__hex, *s);
      if (!h) return false;
      bits = bits * 16 + (uint64_t)(h - onsa__hex);
    }
    if (n == 16 && kind == ONSA_PARAM_F64) memcpy(x, &bits, sizeof bits);
    if (n == 8 && kind == ONSA_PARAM_F32) {
      uint32_t u = (uint32_t)bits;
      float v;
      memcpy(&v, &u, sizeof v);
      *x = v;
    }
  } else if (!strcmp(s, "true") || !strcmp(s, "false")) {
    if (kind == ONSA_PARAM_BOOL) *x = *s == 't';
  } else {
    bool neg = *s == '-';
    s += neg;
    if (!*s || strlen(s) > 10) return false;
    double v = 0;
    for (; *s; s++) {
      if (!onsa__digit(*s)) return false;
      v = v * 10 + (*s - '0');
    }
    if (kind != ONSA_PARAM_BOOL && kind != ONSA_PARAM_F32 && kind != ONSA_PARAM_F64) *x = neg ? -v : v;
  }
  return true;
}

// S-1480: Accept any nonempty version and validate even long unknown IDs.
static bool onsa__lines(onsa__input* in, const onsa__flow* f, double* tmp, char* id, size_t cap) {
  for (const char* s = onsa__header; *s; s++) if (onsa__next(in) != *s) return false;
  int c = onsa__next(in);
  if (c == '\n') return false;
  while (c != '\n') {
    if (c < 0) return false;
    c = onsa__next(in);
  }
  for (;;) {
    size_t n = 0;
    /* Keep one excess byte to distinguish a long unknown ID from its prefix. */
    while ((c = onsa__next(in)) != ' ' && c != '\n') {
      int l = onsa__lower(c);
      if (!(l >= 'a' && l <= 'z') && !onsa__digit(c) && c != '_' && c != '.') return false;
      if (n <= cap) id[n++] = (char)c;
    }
    id[n] = 0;
    if (c == '\n') return !strcmp(id, "end");
    if (!n || onsa__next(in) != '=' || onsa__next(in) != ' ') return false;
    uint32_t i = 0;
    while (i < f->param_count && strcmp(id, f->params[i].info->id)) i++;
    /* S-1552: consume arbitrary bytes through LF. No valid value exceeds 18 bytes. */
    char s[19];
    n = 0;
    while ((c = onsa__next(in)) != '\n') {
      if (c < 0) return false;
      if (i < f->param_count && n < sizeof s) s[n++] = (char)c;
    }
    if (i == f->param_count) continue;
    if (!isnan(tmp[i])) return false;
    double x = NAN;
    if (n < sizeof s && !memchr(s, 0, n)) {
      s[n] = 0;
      if (!onsa__state_value(s, f->params[i].info->kind, &x)) x = NAN;
    }
    tmp[i] = isfinite(x) ? x : onsa__bounds(&f->params[i]).def;
  }
}

static bool onsa__load(const onsa__flow* f, onsa__value* values, onsa__input* in) {
  double* tmp = malloc(f->param_count * sizeof *tmp);
  if (!tmp) return false;
  size_t cap = 3; /* end */
  for (uint32_t i = 0; i < f->param_count; i++) {
    size_t len = strlen(f->params[i].info->id);
    if (cap < len) cap = len;
    tmp[i] = NAN; /* unseen */
  }
  char* id = malloc(cap + 2);
  bool ok = id && onsa__lines(in, f, tmp, id, cap);
  if (ok) for (uint32_t i = 0; i < f->param_count; i++) {
    const onsa__param* p = &f->params[i];
    atomic_store(&values[i].value, onsa__snap(p, isnan(tmp[i]) ? onsa__bounds(p).def : tmp[i]));
  }
  free(id);
  free(tmp);
  return ok;
}

/* §14.3: std.dsp.line~(1.0, 0.002), including the F32 rounding of the
   length and the distance from the end (no accumulation of rounding errors). */
static bool onsa__allocate_fade(onsa__instance* s, uint32_t channels, float rate) {
  if (!channels) return true;
  float n = 0.002f * rate + 0.5f;
  if (!(n >= 1)) return true;
  s->fade_len = n >= 0x1p32f ? UINT32_MAX : (uint32_t)n;
  if (SIZE_MAX / sizeof(float) / channels < s->fade_len) return false;
  s->fade = malloc((size_t)channels * s->fade_len * sizeof(float));
  s->faded = malloc((size_t)channels * sizeof *s->faded);
  return s->fade && s->faded;
}

static void onsa__fade(onsa__call* c) {
  onsa__instance* s = c->inst;
  float step = 1.0f / (float)s->fade_len;
  uint32_t left = s->fade_len - s->fade_pos;
  for (uint32_t ch = 0; ch < c->flow->in_channels; ch++) {
    float* b = s->fade + (size_t)ch * s->fade_len;
    for (uint32_t i = 0; i < c->frames; i++)
      b[i] = c->in[ch][i] * (1.0f - (float)(left - 1 - i) * step);
    s->faded[ch] = b;
  }
  s->fade_pos += c->frames;
  c->in = s->faded;
}

static uint32_t onsa__span(const onsa__call* c, uint32_t frames) {
  const onsa__instance* s = c->inst;
  if (c->flow->per_frame && frames > s->limit) frames = s->limit;
  uint32_t left = s->fade_len - s->fade_pos;
  return left && frames > left ? left : frames;
}

static uint32_t onsa__play_value(const onsa__call* c, const onsa__host* h, uint32_t time) {
  if (!h->playing) return ONSA_TRANSPORT_STOP;
  /* Only the choice of START or CONTINUE uses the beat advanced to the cut. */
  if (!onsa__has_beat(h)) return ONSA_TRANSPORT_START;
  double beat = h->beat;
  if (time > h->time) beat += (time - h->time) * onsa__host_value(h, ONSA_HOST_TEMPO) / 60 / c->inst->rate;
  return isfinite(beat) && beat != 0 ? ONSA_TRANSPORT_CONTINUE : ONSA_TRANSPORT_START;
}

static bool onsa__is_transport(const onsa__call* c, const onsa__event* e) {
  return c->flow->inputs[e->input].kind == ONSA_EVENT_TRANSPORT_EVENT;
}

/* Reconcile the flow with the host at the head of an interval, before the notes retained at the cut. A change still
   in the queue comes later, so the state here is the one before it. */
static void onsa__begin(onsa__call* c) {
  const onsa__flow* f = c->flow;
  c->head = 0;
  if (!c->transports) return;
  uint32_t k = 0;
  while (k < c->count && !onsa__is_transport(c, &c->inst->pending[k])) k++;
  onsa__host h = k < c->count || c->play.time >= c->pos ? c->prior : c->play;
  if (k < c->count) h.playing = c->inst->pending[k].value == ONSA_TRANSPORT_STOP;
  if (h.playing == c->inst->playing) return;
  if (c->transports > c->inst->capacity) { c->inst->dropped = true; return; }
  uint32_t v = onsa__play_value(c, &h, c->pos);
  for (uint32_t i = 0; i < f->input_count; i++)
    if (f->inputs[i].kind == ONSA_EVENT_TRANSPORT_EVENT) f->put(c->events, c->head++, 0, i, v);
  c->inst->playing = h.playing;
}

/* The keys held after the message `e`, if it is one of the input of `p`. */
static void onsa__hold(const onsa__keys* p, uint16_t* held, const onsa__event* e) {
  uint32_t status = e->value >> 16, key = e->value >> 8 & 255, kind = status & 0xf0;
  if (p->input != e->input || key >= 128 || (kind != 0x80 && kind != 0x90)) return;
  uint16_t bit = (uint16_t)(1u << (status & 15));
  if (kind == 0x90 && (e->value & 255)) held[key] |= bit;
  else held[key] &= (uint16_t)~bit;
}

/* Whether the events at pos that do not fit may move one frame (S-1477), counted once a frame: the one judgment of
   making room and of the cut. */
static bool onsa__move(onsa__call* c) {
  if (c->moved == c->pos + 1) return true;
  if (c->moves == 8 || c->pos + 1 == c->end) return false;
  c->moves++;
  c->moved = c->pos + 1;
  return true;
}

/* The end of the next interval, at most `next`, and the number of the events it takes. The transport at the head can
   take the places of the last events of a full queue. Cut before the first that does not fit, or, when it is at pos,
   move it one frame (S-1477). So no event is ever left behind pos. */
static uint32_t onsa__cut(onsa__call* c, uint32_t next, uint32_t* taken) {
  onsa__instance* s = c->inst;
  uint32_t n = 0;
  while (n < c->count && s->pending[n].time < next) {
    const uint32_t k = onsa__is_transport(c, &s->pending[n]) ? c->transports : 1, t = s->pending[n].time;
    if (c->head + n + k <= s->capacity) { n += k; continue; }
    if (t > c->pos) next = t;
    else if (onsa__move(c)) next = c->pos + 1;
    else {
      c->count -= k;
      memmove(s->pending + n, s->pending + n + k, (c->count - n) * sizeof *s->pending);
      s->dropped = true;
      continue;
    }
    while (n && s->pending[n - 1].time >= next) n--;
    break;
  }
  *taken = n;
  return next;
}

/* The pending positions are absolute within the host call. Convert just the
   prefix before the cut, retaining events at the cut for the new parameters. */
static void onsa__run(onsa__call* c, uint32_t end) {
  const onsa__flow* f = c->flow;
  onsa__instance* s = c->inst;
  while (c->pos < end) {
    uint32_t n, next = onsa__cut(c, c->pos + onsa__span(c, end - c->pos), &n);
    c->frames = next - c->pos;
    for (uint32_t i = 0; i < n; i++) {
      const onsa__event* e = &s->pending[i];
      f->put(c->events, c->head + i, e->time - c->pos, e->input, e->value);
      if (onsa__is_transport(c, e)) s->playing = e->value != ONSA_TRANSPORT_STOP;
      else for (uint32_t k = 0; k < s->ports; k++) onsa__hold(&s->keys[k], s->keys[k].held, e);
    }
    c->count -= n;
    if (c->count && n) memmove(s->pending, s->pending + n, c->count * sizeof *s->pending);
    for (uint32_t i = 0; i < c->count && s->pending[i].time < next; i++) s->pending[i].time = next;
    c->len = c->head + n;
    const float** in = c->in;
    if (s->fade_pos < s->fade_len) onsa__fade(c);
    c->invoke(c);
    c->in = in;
    c->params = NULL;
    c->pos = next;
    for (uint32_t i = 0; i < f->in_channels; i++) c->in[i] += c->frames;
    for (uint32_t i = 0; i < f->out_channels; i++) c->out[i] += c->frames;
    if (next < c->end) onsa__begin(c);
  }
}

static void onsa__change_host(onsa__call* c, onsa__host h) {
  if (h.time < c->pos) h.time = c->pos;
  for (uint32_t i = 0; c->pos < h.time && i < c->flow->host_count; i++) {
    uint32_t k = c->flow->hosts[i].kind;
    if (onsa__host_value(&c->host, k) != onsa__host_value(&h, k)) onsa__run(c, h.time);
  }
  c->host = h;
}

static uint32_t onsa__position(const onsa__call* c, uint32_t time) {
  uint32_t last = c->count ? c->inst->pending[c->count - 1].time : c->pos;
  return time < last ? last : time;
}

static bool onsa__room(onsa__call* c, uint32_t time, uint32_t need) {
  onsa__instance* s = c->inst;
  if (need > s->capacity) { s->dropped = true; return false; }
  /* Each run advances pos: the ordered queue ends at or after pos. */
  while (c->count + c->head + need > s->capacity) {
    uint32_t last = onsa__position(c, c->pos);
    if (time > last) onsa__run(c, time);
    else if (last > c->pos) onsa__run(c, last);
    else {
      if (!onsa__move(c)) {
        s->dropped = true;
        return false;
      }
      onsa__run(c, c->pos + 1);
    }
  }
  return true;
}

static void onsa__transport(onsa__call* c, onsa__host h) {
  const onsa__flow* f = c->flow;
  if (h.playing != c->play.playing && onsa__room(c, h.time, c->transports)) {
    h.time = onsa__position(c, h.time);
    uint32_t v = onsa__play_value(c, &h, h.time);
    for (uint32_t i = 0; i < f->input_count; i++)
      if (f->inputs[i].kind == ONSA_EVENT_TRANSPORT_EVENT)
        c->inst->pending[c->count++] = (onsa__event){ h.time, i, v };
  }
  if (h.time > c->play.time) c->prior = c->play;
  c->play = h;
}

static void onsa__midi(onsa__call* c, uint32_t time, onsa__keys* p, uint32_t status, uint32_t key, uint32_t v) {
  if (!onsa__room(c, time, 1)) return;
  time = onsa__position(c, time);
  c->inst->pending[c->count++] = (onsa__event){ time, p->input, status << 16 | key << 8 | v };
}

/* The keys of `p` held after the queue: the table is of what the flow was given. */
static void onsa__held(const onsa__call* c, const onsa__keys* p, uint16_t held[128]) {
  memcpy(held, p->held, sizeof p->held);
  for (uint32_t i = 0; i < c->count; i++) onsa__hold(p, held, &c->inst->pending[i]);
}

static void onsa__note(onsa__call* c, uint32_t time, int port, int ch, int key, bool on, double velocity) {
  bool any = port == -1 || ch == -1 || key == -1;
  if ((on && any) || port < -1 || ch < -1 || ch >= 16 || key < -1 || key >= 128) return;
  uint32_t v = velocity > 0 ? (uint32_t)round(fmin(velocity, 1) * 127) : 0;
  for (uint32_t i = 0; i < c->inst->ports; i++) {
    if (port != -1 && (uint32_t)port != i) continue;
    onsa__keys* p = &c->inst->keys[i];
    if (!any) {
      onsa__midi(c, time, p, (on ? 0x90 : 0x80) | ch, key, on && !v ? 1 : v);
      continue;
    }
    uint16_t held[128];
    onsa__held(c, p, held);
    for (int k = 0; k < 128; k++) {
      if (!held[k] || (key != -1 && key != k)) continue;
      for (int j = 0; j < 16; j++) {
        if ((ch != -1 && ch != j) || !(held[k] >> j & 1)) continue;
        /* Making room runs an interval, which can drop events or reset the flow before this note off. */
        const uint32_t pos = c->pos;
        const bool room = onsa__room(c, time, 1);
        if (c->pos != pos) onsa__held(c, p, held);
        if (room && (held[k] >> j & 1)) onsa__midi(c, time, p, 0x80 | j, k, v);
      }
    }
  }
}

static void onsa__instance_free(onsa__instance* i) {
  free(i->fade);
  free(i->faded);
  free(i->state);
  free(i->bulk);
  free(i->events);
  free(i->pending);
  free(i->output);
  free(i->keys);
  *i = (onsa__instance){ 0 };
}

static bool onsa__instance_start(onsa__instance* i, const onsa__flow* f, float sample_rate) {
  i->state = malloc(f->size);
  i->bulk = f->bulk_size != 0 ? malloc(f->bulk_size) : NULL;
  return i->state && (i->bulk || !f->bulk_size) && f->init(i->state, i->bulk, sample_rate) == 0
      && onsa__allocate_fade(i, f->in_channels, sample_rate);
}
#endif
