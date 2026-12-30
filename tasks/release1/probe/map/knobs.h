/* S-1608 の 1〜7 を字のとおりに書いた写し。段に寄せる所は本物の runtime/c/plugin/onsa__plugin.h の onsa__snap */
#pragma once
#pragma GCC diagnostic ignored "-Wunused-function"
#include "plugin/onsa__plugin.h"
typedef struct { onsa_param_info i; onsa__param p; const uint32_t* ids; int n_ids; char name[96]; } K;
static int digits(const char* s) { const char* d = strchr(s, '.'); if (!d) return 0; int n = strlen(d + 1); while (n && d[n] == '0') n--; return n; }
static double pt(const K* k, double n) { double x = fma(n, k->p.inc, k->p.base) / k->p.scale; return k->i.kind == ONSA_PARAM_F32 ? (float)x : x; }
/* params.rs の grid・decimal_grid と同じ計算（字は指数の無い 10 進で渡す） */
static K flt(int f64, const char* lo, const char* hi, const char* st, const char* def, int lg) {
  K k = { 0 }; k.i.kind = f64 ? ONSA_PARAM_F64 : ONSA_PARAM_F32;
#define V(s) (f64 ? strtod(s, 0) : (double)strtof(s, 0))
  k.i.v.f.min = V(lo); k.i.v.f.max = V(hi); k.i.v.f.def = V(def); k.i.v.f.step = st ? V(st) : 0; k.i.v.f.scale = lg;
  if (st) {
    int n = digits(lo) > digits(st) ? digits(lo) : digits(st); char b[64];
#define S(s) (snprintf(b, sizeof b, "%se%d", s, n), strtod(b, 0))
    double base = S(lo), inc = S(st), top = S(hi), last = floor((top - base) / inc);
    k.p = (onsa__param){ 0, base, inc, pow(10, n), last };
    if (last > 0 && pt(&k, last) > k.i.v.f.max) k.p.last--;
  } else k.p = (onsa__param){ 0, k.i.v.f.min, 0, 1, 0 };
  snprintf(k.name, sizeof k.name, "%s %s..%s step %s%s", f64 ? "F64" : "F32", lo, hi, st ? st : "-", lg ? " log" : "");
  return k;
}
static K num(int kind, int64_t lo, int64_t hi, int64_t st, int64_t def, int lg) {
  K k = { 0 }; k.i.kind = kind; k.i.v.i.min = lo; k.i.v.i.max = hi; k.i.v.i.step = st; k.i.v.i.def = def; k.i.v.i.scale = lg;
  k.p = (onsa__param){ 0, lo, st, 1, floor((double)(hi - lo) / st) };
  snprintf(k.name, sizeof k.name, "int %lld..%lld step %lld%s", (long long)lo, (long long)hi, (long long)st, lg ? " log" : ""); return k;
}
static K boolean(void) { K k = { 0 }; k.i.kind = ONSA_PARAM_BOOL; k.p = (onsa__param){ 0, 0, 1, 1, 1 }; strcpy(k.name, "Bool"); return k; }
static K enumeration(const uint32_t* ids, int n, uint32_t def) {
  uint32_t lo = ids[0], hi = ids[0]; for (int i = 1; i < n; i++) { if (ids[i] < lo) lo = ids[i]; if (ids[i] > hi) hi = ids[i]; }
  K k = num(ONSA_PARAM_U32, lo, hi, 1, def, 0); k.ids = ids; k.n_ids = n; snprintf(k.name, sizeof k.name, "enum of %d, ids %u..%u", n, lo, hi); return k;
}
static double road(K* k, double x) {           /* §14.3 の道。enum は M11-05 の字 */
  k->p.info = &k->i;
  if (!k->ids) return onsa__snap(&k->p, x);
  double r = floor(x + 0.5); for (int i = 0; i < k->n_ids; i++) if (r == k->ids[i]) return r;
  return k->i.v.i.def;
}
static double host(K* k, double x) { k->p.info = &k->i; return onsa__to_host(&k->p, x); }
static double A(K* k) { k->p.info = &k->i; return host(k, onsa__bounds(&k->p).min); }
static double Bv(K* k) { k->p.info = &k->i; onsa__range r = onsa__bounds(&k->p); return k->p.inc != 0 ? pt(k, k->p.last) : r.max; }
static double B(K* k) { return host(k, Bv(k)); }
static double to_t(K* k, double x) { double a = A(k), w = B(k) - a; return w == 0 ? 0 : (host(k, x) - a) / w; }
static double from_t(K* k, double t) {         /* 規則 1〜4 */
  double a = A(k), w = B(k) - a; k->p.info = &k->i;
  if (!(t > 0) || w == 0) return t != t && k->ids ? (double)k->i.v.i.def : onsa__bounds(&k->p).min;
  if (t >= 1) return Bv(k);
  double h = a + t * w; return road(k, onsa__bounds(&k->p).log ? exp2(h) : h);
}
static double defv(K* k) { k->p.info = &k->i; return road(k, onsa__bounds(&k->p).def); }
static int same_t(double t, double u) { return t == u || (float)t == (float)u; }
/* 規則 5。順は字に無いので、書いてある順（今の値、default）に見る */
static double recv(K* k, double t, double cur) {
  if (same_t(t, to_t(k, cur))) return cur;
  if (same_t(t, to_t(k, defv(k)))) return defv(k);
  return from_t(k, t);
}
