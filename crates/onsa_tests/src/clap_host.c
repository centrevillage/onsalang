/* clap_host.c - a CLAP host for the tests of the plugin of Onsa (M10-01 U1/t, spec 14.3, CLAP 1.2.10 headers).
 * usage: host <shared library of the plugin>; the commands come from stdin as words (any white space), the answers go to stdout.
 * Each command answers with lines that start with a tag, and ends with "done". Strings are written as hex of their bytes
 * ("~" is NULL, "-" is empty), so that any byte is exact. A float is 8 hex digits of its bits. A library that signals
 * (SIGSEGV, SIGABRT, ...) ends the host with the exit code from the shared driver preamble, with no crash report.
 *   descs                    -> count N, then desc I clap M.m.r id H name H vendor H version H features H,H url H manual H support H text H
 *   create <hex id>          -> instance K desc H   |   null  (create_plugin gave NULL)  |  init-false     (K is the current instance)
 *   create-old <hex id>      -> null (incompatible version 0)
 *   select K                 -> select K           (the commands below act on the current instance)
 *   ports                    -> ports in N out M, then port in|out I id N name H flags N ch N type H pair N|~  (audio-ports, 14.3)
 *   activate <rate> <max>    -> activate 0|1       (min frames 1; the ports are scanned first, the buffers are made when it gave true)
 *   latency                  -> latency N changed C (latency.get; C counts clap_host_latency.changed of this instance, from its create)
 *   tail                     -> tail N             (tail.get)
 *   params                   -> params N, then param I id U flags U cookie 0|1 name H module H min B max B def B | params none
 *                               (H ends in ! if no NUL in the array. B is 16 hex digits of the bits of a double.)
 *   value <id>               -> value 1 B | value 0
 *   stateext                 -> stateext 0|1
 *   text <id> <cap> <B>      -> text 0|1 H ok|over (H ends in ! if no NUL, over if any byte at or past cap changed)
 *   parse <id> <H>           -> parse 0|1 B
 *   save <max> <limit>       -> save 0|1 writes N H (max bytes per call, error at limit, -1 for no error)
 *   load <max> <fail> <H>    -> load 0|1 rescan N flags F (max bytes per call, error at fail, -1 for no error)
 *   host-params <0|1>        -> host-params 0|1 (whether subsequent hosts give clap.params)
 *   rescans                  -> rescans N flags F (from create)
 *   locale                   -> locale <name>|none (a decimal comma)
 *   events <n> {<frame> <value|mod> <space> <id> <B>}*n -> events N (frames from the start of the next process, in order)
 *   flush <n> {0 <value|mod> <space> <id> <B>}*n -> flush ok
 *   process <separate|inplace> <k> <n1> .. <nk> then, for each input port and channel, n1+..+nk hex words
 *                            -> process S1 .. Sk (the clap_process_status of each call), aliased I J (an input and an output port that
 *                               got one buffer, for each pair), out P C <hex words> (each output port and channel; the buffers are
 *                               filled with 7fc0dead first, so a sample the plugin did not write shows)
 *   reset | deactivate | destroy -> reset ok | deactivate ok | destroy ok  (start_processing is called with the first process,
 *                               stop_processing before deactivate; destroy ends what is open first; at the end of the input the
 *                               instances that are left are closed and destroyed)
 * The same buffer (inplace) is given only to a pair that the input port names in in_place_pair and that has the same channels. */
#include <clap/entry.h>
#include <clap/events.h>
#include <clap/ext/audio-ports.h>
#include <clap/ext/latency.h>
#include <clap/ext/params.h>
#include <clap/ext/state.h>
#include <clap/ext/tail.h>
#include <clap/factory/plugin-factory.h>
#include <clap/plugin.h>
#include <clap/process.h>
#include <dlfcn.h>
#include <locale.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXI 8
#define MAXP 16
#define MAXC 2
#define MAXK 64
typedef struct {
  const clap_plugin_t *p;
  clap_host_t host;
  unsigned changed, in_ports, out_ports;
  int alive, active, processing;
  uint32_t max;
  int64_t steady;
  unsigned rescans, rescan_flags; /* clap_host_params.rescan of this instance, from its create */
  int no_params;                  /* this host gives no clap.params */
  clap_audio_port_info_t port[2][MAXP];
  float *buf[2][MAXP][MAXC];
} Inst;

static Inst insts[MAXI];
static unsigned ninst, cur;

static void on_changed(const clap_host_t *h) { ((Inst *)h->host_data)->changed++; }
static const clap_host_latency_t host_latency = { on_changed };
static void on_rescan(const clap_host_t *h, clap_param_rescan_flags flags) {
  Inst *s = (Inst *)h->host_data;
  s->rescans++;
  s->rescan_flags |= flags;
}
static void on_clear(const clap_host_t *h, clap_id id, clap_param_clear_flags flags) { (void)h; (void)id; (void)flags; }
static void host_nop(const clap_host_t *h) { (void)h; }
static const clap_host_params_t host_params = { on_rescan, on_clear, host_nop };
static int give_params = 1; /* the command host-params */
static const void *host_ext(const clap_host_t *h, const char *id) {
  if (strcmp(id, CLAP_EXT_PARAMS) == 0 && !((Inst *)h->host_data)->no_params) return &host_params;
  return strcmp(id, CLAP_EXT_LATENCY) == 0 ? &host_latency : NULL;
}
static bool refuse(const clap_output_events_t *l, const clap_event_header_t *e) { (void)l; (void)e; return false; }

static void hex(const char *s) {
  if (!s) { printf("~"); return; }
  if (!*s) { printf("-"); return; }
  for (; *s; s++) printf("%02x", (unsigned char)*s);
}
static char *unhex(const char *w) {
  size_t n = strlen(w) / 2;
  char *s = malloc(n + 1);
  for (size_t i = 0; i < n; i++) { unsigned v = 0; if (sscanf(w + 2 * i, "%2x", &v) != 1) v = 0; s[i] = (char)v; }
  s[n] = 0;
  return s;
}
static void features(const char *const *f) {
  if (!f) { printf("~"); return; }
  if (!*f) printf("-");
  for (; *f; f++) { hex(*f); if (f[1]) printf(","); }
}
static void desc_line(unsigned i, const clap_plugin_descriptor_t *d) {
  printf("desc %u clap %u.%u.%u id ", i, d->clap_version.major, d->clap_version.minor, d->clap_version.revision);
  hex(d->id); printf(" name "); hex(d->name); printf(" vendor "); hex(d->vendor); printf(" version "); hex(d->version);
  printf(" features "); features(d->features); printf(" url "); hex(d->url); printf(" manual "); hex(d->manual_url);
  printf(" support "); hex(d->support_url); printf(" text "); hex(d->description); printf("\n");
}

static const clap_plugin_factory_t *factory;
static const clap_plugin_audio_ports_t *ports_of(Inst *s) {
  return (const clap_plugin_audio_ports_t *)s->p->get_extension(s->p, CLAP_EXT_AUDIO_PORTS);
}
static int scan(Inst *s) {
  const clap_plugin_audio_ports_t *ap = ports_of(s);
  if (!ap) return 0;
  s->in_ports = ap->count(s->p, true);
  s->out_ports = ap->count(s->p, false);
  if (s->in_ports > MAXP || s->out_ports > MAXP) return 0;
  for (int d = 0; d < 2; d++)
    for (unsigned i = 0; i < (d ? s->in_ports : s->out_ports); i++)
      if (!ap->get(s->p, i, d == 1, &s->port[d][i]) || s->port[d][i].channel_count > MAXC) return 0;
  return 1;
}
/* index 0 of port[] is the output, 1 the input (the same d as above: d == 1 is input) */
static void print_ports(Inst *s) {
  printf("ports in %u out %u\n", s->in_ports, s->out_ports);
  for (int d = 1; d >= 0; d--)
    for (unsigned i = 0; i < (d ? s->in_ports : s->out_ports); i++) {
      const clap_audio_port_info_t *q = &s->port[d][i];
      printf("port %s %u id %u name ", d ? "in" : "out", i, q->id);
      hex(q->name);
      printf(" flags %u ch %u type ", q->flags, q->channel_count);
      hex(q->port_type);
      if (q->in_place_pair == CLAP_INVALID_ID) printf(" pair ~\n"); else printf(" pair %u\n", q->in_place_pair);
    }
}

#define MAXE 256
/* The events of the commands "events" and "flush": the frame of each (from the first frame of the whole "process" command, not of one
 * call) and the event itself. */
typedef union {
  clap_event_header_t h;
  clap_event_param_value_t value;
  clap_event_param_mod_t mod;
} Ev;
typedef struct { unsigned n; uint32_t pos[MAXE]; Ev ev[MAXE]; } Evs;
static Evs queued;

static uint32_t list_size(const clap_input_events_t *l) { return ((const Evs *)l->ctx)->n; }
static const clap_event_header_t *list_get(const clap_input_events_t *l, uint32_t i) {
  const Evs *e = (const Evs *)l->ctx;
  return i < e->n ? &e->ev[i].h : NULL;
}
static double read_double(void) {
  unsigned long long w;
  double v;
  if (scanf(" %llx", &w) != 1) exit(2);
  uint64_t u = w;
  memcpy(&v, &u, 8);
  return v;
}
static unsigned long long bits_of(double v) {
  uint64_t u;
  memcpy(&u, &v, 8);
  return u;
}
/* n, then n times: <frame> <value|mod> <space id> <param id> <16 hex digits of the double>; the frames do not go down (CLAP's rule
 * for a host). */
static void read_events(Evs *e) {
  if (scanf(" %u", &e->n) != 1 || e->n > MAXE) exit(2);
  for (unsigned i = 0; i < e->n; i++) {
    unsigned pos, space, id;
    char kind[8];
    if (scanf(" %u %7s %u %u", &pos, kind, &space, &id) != 4 || (i && pos < e->pos[i - 1])) exit(2);
    double v = read_double();
    e->pos[i] = pos;
    Ev *ev = &e->ev[i];
    memset(ev, 0, sizeof *ev);
    if (!strcmp(kind, "value"))
      ev->value = (clap_event_param_value_t){ { sizeof ev->value, pos, (uint16_t)space, CLAP_EVENT_PARAM_VALUE, 0 }, id, NULL, -1, -1, -1, -1, v };
    else if (!strcmp(kind, "mod"))
      ev->mod = (clap_event_param_mod_t){ { sizeof ev->mod, pos, (uint16_t)space, CLAP_EVENT_PARAM_MOD, 0 }, id, NULL, -1, -1, -1, -1, v };
    else
      exit(2);
  }
}
/* A string of an array of the plugin: one with no end inside the array is marked with "!". */
static void hex_in(const char *s, size_t cap) {
  size_t n = 0;
  while (n < cap && s[n]) n++;
  if (!n) printf("-");
  for (size_t i = 0; i < n; i++) printf("%02x", (unsigned char)s[i]);
  if (n == cap) printf("!");
}
static const clap_plugin_params_t *params_of(Inst *s) {
  return (const clap_plugin_params_t *)s->p->get_extension(s->p, CLAP_EXT_PARAMS);
}
static void do_params(Inst *s) {
  const clap_plugin_params_t *e = params_of(s);
  if (!e) { printf("params none\n"); return; }
  uint32_t n = e->count(s->p);
  printf("params %u\n", n);
  for (uint32_t i = 0; i < n; i++) {
    clap_param_info_t q;
    memset(&q, 0x55, sizeof q); /* what the plugin does not write shows */
    if (!e->get_info(s->p, i, &q)) { printf("param %u false\n", i); continue; }
    printf("param %u id %u flags %u cookie %d name ", i, q.id, q.flags, q.cookie != NULL);
    hex_in(q.name, sizeof q.name);
    printf(" module ");
    hex_in(q.module, sizeof q.module);
    printf(" min %016llx max %016llx def %016llx\n", bits_of(q.min_value), bits_of(q.max_value), bits_of(q.default_value));
  }
}

/* ---- the texts of the parameters and the state (M10-02 U2) ---- */

#define TEXT_BUF 512
#define SENTINEL 0x3ff0123456789abcULL /* out_value before text_to_value */

/* The next word as the bytes of its hex digits ("-" is empty), with a NUL after them; *len is the number of bytes. The exact
 * size is allocated, so that a read past the NUL is one past the allocation. */
static unsigned char *read_hex(size_t *len) {
  size_t cap = 64, n = 0;
  char *w = malloc(cap);
  int c = getchar();
  while (c == ' ' || c == '\n' || c == '\t' || c == '\r') c = getchar();
  for (; c != EOF && c != ' ' && c != '\n' && c != '\t' && c != '\r'; c = getchar()) {
    if (n + 1 == cap) w = realloc(w, cap *= 2);
    w[n++] = (char)c;
  }
  w[n] = 0;
  if (!n) exit(2);
  *len = n / 2;
  unsigned char *b = (unsigned char *)unhex(w);
  free(w);
  return b;
}
static void hex_bytes(const unsigned char *b, size_t n) {
  if (!n) printf("-");
  for (size_t i = 0; i < n; i++) printf("%02x", b[i]);
}
/* text <id> <capacity> <bits>: value_to_text into a buffer of that capacity inside a larger one. */
static void do_text(Inst *s) {
  unsigned id, cap;
  const clap_plugin_params_t *e = params_of(s);
  if (scanf(" %u %u", &id, &cap) != 2 || cap >= TEXT_BUF || !e) exit(2);
  double v = read_double();
  unsigned char buf[TEXT_BUF];
  memset(buf, 0xaa, sizeof buf);
  bool ok = e->value_to_text(s->p, id, v, (char *)buf, cap);
  int over = 0;
  for (unsigned i = cap; i < TEXT_BUF; i++) over |= buf[i] != 0xaa;
  printf("text %d ", ok);
  if (ok) hex_in((const char *)buf, cap);
  else printf("-");
  printf(" %s\n", over ? "over" : "ok");
}
/* parse <id> <hex of the text> */
static void do_parse(Inst *s) {
  unsigned id;
  size_t n;
  const clap_plugin_params_t *e = params_of(s);
  if (scanf(" %u", &id) != 1 || !e) exit(2);
  unsigned char *text = read_hex(&n);
  uint64_t u = SENTINEL;
  double v;
  memcpy(&v, &u, 8);
  bool ok = e->text_to_value(s->p, id, (const char *)text, &v);
  printf("parse %d %016llx\n", ok, bits_of(v));
  free(text);
}
static const clap_plugin_state_t *state_of(Inst *s) {
  return (const clap_plugin_state_t *)s->p->get_extension(s->p, CLAP_EXT_STATE);
}
/* A stream of the state: at most max bytes each call; a write gives -1 once limit bytes are taken, a read gives -1 at the byte fail
 * (-1: never). calls ends a loop that goes on after the end or an error. */
typedef struct {
  unsigned char *data;
  size_t len, cap, pos, max, calls;
  long long limit, fail;
} Stream;
static int64_t on_write(const clap_ostream_t *o, const void *buffer, uint64_t size) {
  Stream *t = (Stream *)o->ctx;
  if (++t->calls > 1000000) exit(2);
  if (!size) return 0;
  if (t->limit >= 0 && t->len >= (size_t)t->limit) return -1;
  size_t n = size < t->max ? (size_t)size : t->max;
  if (t->limit >= 0 && n > (size_t)t->limit - t->len) n = (size_t)t->limit - t->len;
  if (t->len + n > t->cap) {
    t->cap = (t->len + n) * 2;
    t->data = realloc(t->data, t->cap);
  }
  memcpy(t->data + t->len, buffer, n);
  t->len += n;
  return (int64_t)n;
}
static int64_t on_read(const clap_istream_t *i, void *buffer, uint64_t size) {
  Stream *t = (Stream *)i->ctx;
  if (++t->calls > 1000000) exit(2);
  if (t->fail >= 0 && t->pos >= (size_t)t->fail) return -1;
  size_t n = t->len - t->pos;
  if (n > size) n = (size_t)size;
  if (n > t->max) n = t->max;
  if (t->fail >= 0 && n > (size_t)t->fail - t->pos) n = (size_t)t->fail - t->pos;
  memcpy(buffer, t->data + t->pos, n);
  t->pos += n;
  return (int64_t)n;
}
/* save <max> <limit> */
static void do_save(Inst *s) {
  Stream t = { .limit = -1, .fail = -1 };
  const clap_plugin_state_t *e = state_of(s);
  unsigned long long max;
  if (scanf(" %llu %lld", &max, &t.limit) != 2 || !max || !e) exit(2);
  t.max = (size_t)max;
  clap_ostream_t o = { &t, on_write };
  bool ok = e->save(s->p, &o);
  printf("save %d writes %zu ", ok, t.calls);
  hex_bytes(t.data, t.len);
  printf("\n");
  free(t.data);
}
/* load <max> <fail> <hex of the state>; the line has the calls of clap_host_params.rescan made by this load. */
static void do_load(Inst *s) {
  Stream t = { .limit = -1, .fail = -1 };
  const clap_plugin_state_t *e = state_of(s);
  unsigned long long max;
  if (scanf(" %llu %lld", &max, &t.fail) != 2 || !max || !e) exit(2);
  t.max = (size_t)max;
  t.data = read_hex(&t.len);
  unsigned before = s->rescans, flags = s->rescan_flags;
  s->rescan_flags = 0;
  clap_istream_t i = { &t, on_read };
  bool ok = e->load(s->p, &i);
  printf("load %d rescan %u flags %u\n", ok, s->rescans - before, s->rescan_flags);
  s->rescan_flags |= flags;
  free(t.data);
}
/* locale: the first of these names that the machine has and whose decimal point is a comma. */
static void do_locale(void) {
  static const char *const names[] = { "de_DE.UTF-8", "fr_FR.UTF-8", "de_DE.utf8", "fr_FR.utf8" };
  for (unsigned i = 0; i < sizeof names / sizeof names[0]; i++)
    if (setlocale(LC_ALL, names[i]) && strcmp(localeconv()->decimal_point, ",") == 0) {
      printf("locale %s\n", names[i]);
      return;
    }
  setlocale(LC_ALL, "C");
  printf("locale none\n");
}

#if defined(__APPLE__) && defined(__MACH__) && !defined(ONSA_DRIVER_SANITIZED)
/* R-646: measure only the fresh audio thread, with a control allocation. */
#include <pthread.h>
extern void (*malloc_logger)(uint32_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t, uint32_t);
static pthread_t audio;
static volatile unsigned allocations;
static void log_malloc(uint32_t type, uintptr_t a, uintptr_t b, uintptr_t c, uintptr_t r, uint32_t skip) {
  (void)a; (void)b; (void)c; (void)r; (void)skip;
  if ((type & 2) && pthread_equal(audio, pthread_self())) allocations++;
}
typedef struct { const clap_plugin_t *p; const clap_process_t *pr; } First;
static void *first_process(void *arg) {
  First *f = arg;
  audio = pthread_self(); malloc_logger = log_malloc;
  void *volatile control = malloc(1);
  if (!allocations) exit(2);
  allocations = 0;
  int status = f->p->process(f->p, f->pr);
  malloc_logger = NULL; free(control);
  if (allocations) { fprintf(stderr, "first process allocated\n"); exit(2); }
  printf(" %d", status);
  return NULL;
}
#endif
static void do_process(Inst *s) {
  char mode[16];
  unsigned k, n[MAXK], total = 0;
  if (scanf(" %15s %u", mode, &k) != 2 || !k || k > MAXK) exit(2);
  for (unsigned i = 0; i < k; i++) { if (scanf(" %u", &n[i]) != 1 || n[i] > s->max) exit(2); total += n[i]; }
  float *in[MAXP][MAXC], *out[MAXP][MAXC];
  for (unsigned p = 0; p < s->in_ports; p++)
    for (unsigned c = 0; c < s->port[1][p].channel_count; c++) {
      in[p][c] = malloc((total + 1) * sizeof(float));
      for (unsigned t = 0; t < total; t++) { unsigned w; if (scanf(" %x", &w) != 1) exit(2); memcpy(&in[p][c][t], &w, 4); }
    }
  for (unsigned p = 0; p < s->out_ports; p++)
    for (unsigned c = 0; c < s->port[0][p].channel_count; c++) out[p][c] = malloc((total + 1) * sizeof(float));
  int alias[MAXP];
  for (unsigned p = 0; p < s->in_ports; p++) {
    alias[p] = -1;
    for (unsigned j = 0; j < s->out_ports && strcmp(mode, "inplace") == 0; j++)
      if (s->port[1][p].in_place_pair == s->port[0][j].id && s->port[1][p].channel_count == s->port[0][j].channel_count) alias[p] = (int)j;
  }
  if (!s->processing) { if (!s->p->start_processing(s->p)) exit(2); s->processing = 1; }
  static Evs call;
  clap_input_events_t ie = { &call, list_size, list_get };
  unsigned next = 0;
  if (queued.n && queued.pos[queued.n - 1] >= total) exit(2);
  clap_output_events_t oe = { NULL, refuse };
  printf("process");
  unsigned at = 0;
  for (unsigned i = 0; i < k; at += n[i], i++) {
    float *ip[MAXP][MAXC], *op[MAXP][MAXC];
    for (call.n = 0; next < queued.n && queued.pos[next] < at + n[i]; next++, call.n++) {
      call.ev[call.n] = queued.ev[next];
      call.ev[call.n].h.time = queued.pos[next] - at;
    }
    clap_audio_buffer_t ib[MAXP], ob[MAXP];
    for (unsigned j = 0; j < s->out_ports; j++)
      for (unsigned c = 0; c < s->port[0][j].channel_count; c++) {
        op[j][c] = s->buf[0][j][c];
        for (unsigned t = 0; t < n[i]; t++) { uint32_t w = 0x7fc0dead; memcpy(&op[j][c][t], &w, 4); }
      }
    for (unsigned p = 0; p < s->in_ports; p++)
      for (unsigned c = 0; c < s->port[1][p].channel_count; c++) {
        ip[p][c] = alias[p] >= 0 ? op[alias[p]][c] : s->buf[1][p][c];
        memcpy(ip[p][c], &in[p][c][at], n[i] * sizeof(float));
      }
    for (unsigned p = 0; p < s->in_ports; p++) ib[p] = (clap_audio_buffer_t){ ip[p], NULL, s->port[1][p].channel_count, 0, 0 };
    for (unsigned j = 0; j < s->out_ports; j++) ob[j] = (clap_audio_buffer_t){ op[j], NULL, s->port[0][j].channel_count, 0, 1 };
    clap_process_t pr = { s->steady, n[i], NULL, s->in_ports ? ib : NULL, s->out_ports ? ob : NULL, s->in_ports, s->out_ports, &ie, &oe };
#if defined(__APPLE__) && defined(__MACH__) && !defined(ONSA_DRIVER_SANITIZED)
    if (!s->steady) {
      pthread_t thread; First f = { s->p, &pr };
      if (pthread_create(&thread, NULL, first_process, &f) || pthread_join(thread, NULL)) exit(2);
    } else
#endif
    printf(" %d", (int)s->p->process(s->p, &pr));
    /* §14.3: the plugin must clear a nonzero mask on every output. */
    for (unsigned j = 0; j < s->out_ports; j++) if (ob[j].constant_mask != 0) exit(2);
    s->steady += n[i];
    for (unsigned j = 0; j < s->out_ports; j++)
      for (unsigned c = 0; c < s->port[0][j].channel_count; c++) memcpy(&out[j][c][at], op[j][c], n[i] * sizeof(float));
  }
  queued.n = 0;
  printf("\n");
  for (unsigned p = 0; p < s->in_ports; p++) if (alias[p] >= 0) printf("aliased %u %d\n", p, alias[p]);
  for (unsigned j = 0; j < s->out_ports; j++)
    for (unsigned c = 0; c < s->port[0][j].channel_count; c++) {
      printf("out %u %u", j, c);
      for (unsigned t = 0; t < total; t++) { uint32_t w; memcpy(&w, &out[j][c][t], 4); printf(" %08x", w); }
      printf("\n");
      free(out[j][c]);
    }
  for (unsigned p = 0; p < s->in_ports; p++) for (unsigned c = 0; c < s->port[1][p].channel_count; c++) free(in[p][c]);
}

static void close_inst(Inst *s) {
  if (s->processing) s->p->stop_processing(s->p);
  if (s->active) {
    s->p->deactivate(s->p);
    for (int d = 0; d < 2; d++) for (unsigned i = 0; i < MAXP; i++) for (unsigned c = 0; c < MAXC; c++) { free(s->buf[d][i][c]); s->buf[d][i][c] = NULL; }
  }
  s->processing = s->active = 0;
}

#ifdef ONSA_DRIVER_SANITIZED
/* Short transfers and a truncated second load, on the same instance as the event run. */
static bool check_state(Inst *s) {
  const clap_plugin_state_t *ext = state_of(s);
  Stream t = { .max = 3, .limit = -1, .fail = -1 };
  clap_ostream_t out = { &t, on_write };
  clap_istream_t in = { &t, on_read };
  bool ok = ext && ext->save(s->p, &out) && t.len;
  t.max = 5;
  ok = ok && ext->load(s->p, &in);
  t.pos = 0;
  if (ok) {
    t.len--;
    ok = !ext->load(s->p, &in);
  }
  free(t.data);
  return ok;
}
#endif

int main(int argc, char **argv) {
  if (!onsa_driver_signals()) return 1;
  if (argc != 2) return 2;
  void *lib = dlopen(argv[1], RTLD_NOW);
  const clap_plugin_entry_t *entry = lib ? (const clap_plugin_entry_t *)dlsym(lib, "clap_entry") : NULL;
  if (!entry || !entry->init(argv[1])) { printf("no-entry\n"); return 3; }
  factory = (const clap_plugin_factory_t *)entry->get_factory(CLAP_PLUGIN_FACTORY_ID);
  if (!factory) { printf("no-factory\n"); return 3; }
  char w[512];
  while (scanf(" %511s", w) == 1) {
    Inst *s = &insts[cur];
    if (!strcmp(w, "descs")) {
      printf("count %u\n", factory->get_plugin_count(factory));
      for (unsigned i = 0; i < factory->get_plugin_count(factory); i++) desc_line(i, factory->get_plugin_descriptor(factory, i));
    } else if (!strcmp(w, "create") || !strcmp(w, "create-old")) {
      int old = !strcmp(w, "create-old");
      if (scanf(" %511s", w) != 1 || ninst == MAXI) return 2;
      char *id = unhex(w);
      s = &insts[ninst];
      s->host = (clap_host_t){ CLAP_VERSION_INIT, s, "onsa-test-host", "onsa", "", "1", host_ext, host_nop, host_nop, host_nop };
      s->no_params = !give_params;
      if (old) s->host.clap_version.major = 0;
      s->p = factory->create_plugin(factory, &s->host, id);
      free(id);
      if (!s->p) printf("null\n");
      else if (!s->p->init(s->p)) printf("init-false\n");
      else { s->alive = 1; cur = ninst++; printf("instance %u desc ", cur); hex(s->p->desc->id); printf("\n"); }
    } else if (!strcmp(w, "select")) {
      if (scanf(" %u", &cur) != 1 || cur >= ninst) return 2;
      printf("select %u\n", cur);
    } else if (!strcmp(w, "host-params")) {
      if (scanf(" %d", &give_params) != 1) return 2;
      printf("host-params %d\n", give_params);
    } else if (!strcmp(w, "locale")) {
      do_locale();
    } else if (!s->alive) return 2;
    else if (!strcmp(w, "ports")) {
      if (!scan(s)) printf("no-ports\n"); else print_ports(s);
    } else if (!strcmp(w, "activate")) {
      double rate; unsigned max;
      if (scanf(" %lf %u", &rate, &max) != 2 || !scan(s)) return 2;
      s->max = max;
      s->active = s->p->activate(s->p, rate, 1, max);
      for (int d = 0; s->active && d < 2; d++)
        for (unsigned i = 0; i < (d ? s->in_ports : s->out_ports); i++)
          for (unsigned c = 0; c < s->port[d][i].channel_count; c++) s->buf[d][i][c] = malloc(max * sizeof(float));
      printf("activate %d\n", s->active);
    } else if (!strcmp(w, "latency")) {
      const clap_plugin_latency_t *e = (const clap_plugin_latency_t *)s->p->get_extension(s->p, CLAP_EXT_LATENCY);
      if (e) printf("latency %u changed %u\n", e->get(s->p), s->changed); else printf("latency none\n");
    } else if (!strcmp(w, "tail")) {
      const clap_plugin_tail_t *e = (const clap_plugin_tail_t *)s->p->get_extension(s->p, CLAP_EXT_TAIL);
      if (e) printf("tail %u\n", e->get(s->p)); else printf("tail none\n");
    } else if (!strcmp(w, "params")) {
      do_params(s);
    } else if (!strcmp(w, "value")) {
      unsigned id;
      double v = 0.0;
      const clap_plugin_params_t *e = params_of(s);
      if (scanf(" %u", &id) != 1 || !e) return 2;
      if (e->get_value(s->p, id, &v)) printf("value 1 %016llx\n", bits_of(v)); else printf("value 0\n");
    } else if (!strcmp(w, "events")) {
      read_events(&queued);
      printf("events %u\n", queued.n);
    } else if (!strcmp(w, "flush")) {
      static Evs now;
      const clap_plugin_params_t *e = params_of(s);
      read_events(&now);
      if (!e) return 2;
      clap_input_events_t in = { &now, list_size, list_get };
      clap_output_events_t out = { NULL, refuse };
      e->flush(s->p, &in, &out);
      printf("flush ok\n");
    } else if (!strcmp(w, "process")) {
      if (!s->active) return 2;
      do_process(s);
    } else if (!strcmp(w, "stateext")) {
      printf("stateext %d\n", state_of(s) != NULL);
    } else if (!strcmp(w, "text")) {
      do_text(s);
    } else if (!strcmp(w, "parse")) {
      do_parse(s);
    } else if (!strcmp(w, "save")) {
      do_save(s);
    } else if (!strcmp(w, "load")) {
      do_load(s);
    } else if (!strcmp(w, "rescans")) {
      printf("rescans %u flags %u\n", s->rescans, s->rescan_flags);
    } else if (!strcmp(w, "reset")) {
      if (!s->active) return 2;
      s->p->reset(s->p); printf("reset ok\n");
    } else if (!strcmp(w, "deactivate") || !strcmp(w, "destroy")) {
#ifdef ONSA_DRIVER_SANITIZED
      if (w[2] == 's' && params_of(s) && !check_state(s)) return 3;
#endif
      close_inst(s);
      if (w[2] == 's') { s->p->destroy(s->p); s->alive = 0; }
      printf("%s ok\n", w);
    } else { printf("unknown %s\n", w); return 2; }
    printf("done\n");
    fflush(stdout);
  }
  for (unsigned i = 0; i < ninst; i++) if (insts[i].alive) { close_inst(&insts[i]); insts[i].p->destroy(insts[i].p); }
  entry->deinit();
  return 0;
}
