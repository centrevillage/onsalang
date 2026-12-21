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

/* tools §5. Keep every integer digit (up to 309 for binary64). */
// SPEC-GAP(S-1480): Round ties away from zero. Bool has no unit and a short buffer fails.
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
  const char* num = b ? (x ? "On" : "Off") : onsa__decimal(x, tmp, sizeof tmp);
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
  double x;
  if (p->info->kind == ONSA_PARAM_BOOL) {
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

// SPEC-GAP(S-1480): Accept any nonempty version and validate even long unknown lines.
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
    char s[19];
    n = 0;
    while ((c = onsa__next(in)) != '\n') {
      if (c <= 0 || n == sizeof s - 1) return false;
      s[n++] = (char)c;
    }
    s[n] = 0;
    uint32_t i = 0;
    while (i < f->param_count && strcmp(id, f->params[i].info->id)) i++;
    bool known = i < f->param_count;
    double x = NAN;
    if (!onsa__state_value(s, known ? f->params[i].info->kind : UINT32_MAX, &x)) return false;
    if (!known) continue;
    if (!isnan(tmp[i])) return false;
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
