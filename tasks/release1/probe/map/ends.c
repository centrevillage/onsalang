/* 端: a = 「min の h」と、CLAP が知らせる下の端 onsa__snap(min) は同じか。fma を外すと段の値が変わるか。規則 5 の直しの案 */
#include "knobs.h"
static uint64_t s = 1; static uint32_t rnd(uint32_t n) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return (s >> 20) % n; }
static double fixed5(K* k, double t, double cur) {   /* 案: 端、倍精度で同じ、単精度の値が届いた時だけ単精度で比べる */
  double d = defv(k), tc = to_t(k, cur), td = to_t(k, d);
  if (t <= 0 || t >= 1) return t == tc ? cur : t == td ? d : from_t(k, t);
  if (t == tc) return cur;
  if (t == td) return d;
  if ((double)(float)t == t) { if ((float)tc == (float)t) return cur; if ((float)td == (float)t) return d; }
  return from_t(k, t);
}
static void neigh(K k) {
  long n = 0, a = 0, b = 0, echo = 0, echof = 0;
  for (int i = 0; i < 2000000; i++) {
    double lo = k.i.v.f.min, hi = k.i.v.f.max, u = rnd(1 << 30) / 1073741824.0;
    double x = k.i.v.f.scale ? lo * pow(hi / lo, u) : lo + u * (hi - lo); if (k.i.kind == ONSA_PARAM_F32) x = (float)x;
    double y = k.i.kind == ONSA_PARAM_F32 ? nextafterf((float)x, INFINITY) : x + (hi - lo) * 1e-9; if (y > hi) continue;
    n++; double t = to_t(&k, y); a += recv(&k, t, x) == x; b += fixed5(&k, t, x) == x;
    echo += fixed5(&k, to_t(&k, x), x) != x; echof += fixed5(&k, (float)to_t(&k, x), x) != x;
  }
  printf("%-24s 隣へ動かして無視される: 字のとおり %ld、直しの案 %ld（%ld 回のうち）。案で書き戻しがずれる: 倍 %ld 単 %ld\n", k.name, a, b, n, echo, echof);
}
int main(void) {
  for (int f64 = 0; f64 < 2; f64++) {
    long lo_diff = 0, fm = 0, n = 0; char ex[128] = "", ef[128] = "";
    for (int i = 0; i < 3000000; i++) {
      char a[40], b[40], c[40]; int da = rnd(f64 ? 13 : 7), dc = rnd(f64 ? 13 : 7); double A0 = rnd(2) ? -(double)rnd(20000) : rnd(20000);
      snprintf(a, sizeof a, "%.*f", da + 1, A0 + rnd(1000000) / 1e6); snprintf(c, sizeof c, "%.*f", dc + 1, 0.001 + rnd(3000000) / 1e6); snprintf(b, sizeof b, "%.1f", A0 + 5 + rnd(5000));
      /* 字を型の値の一番短い字に揃えるため、桁を型の精度の中に収める */
      if ((f64 && (strlen(a) > 16 || strlen(c) > 16)) || (!f64 && (strlen(a) > 7 || strlen(c) > 7))) continue;
      K k = flt(f64, a, b, c, a, 0); if (!(k.i.v.f.step > 0) || k.p.last < 1) continue; k.p.info = &k.i; n++;
      if (onsa__snap(&k.p, k.i.v.f.min) != k.i.v.f.min) { if (!lo_diff) snprintf(ex, sizeof ex, "%s: min %.17g snap %.17g", k.name, k.i.v.f.min, onsa__snap(&k.p, k.i.v.f.min)); lo_diff++; }
      double q = rnd((uint32_t)fmin(k.p.last + 1, 1e6)), v = pt(&k, q); volatile double m = q * k.p.inc; double w = (m + k.p.base) / k.p.scale; if (!f64) w = (float)w;
      if (w != v) { if (!fm) snprintf(ef, sizeof ef, "%s, 段 %.0f: %.17g / %.17g", k.name, q, v, w); fm++; }
    }
    printf("%s: %ld 個。snap(min) が min でない %ld（%s）。fma を外すと値の違う段 %ld（%s）\n", f64 ? "F64" : "F32", n, lo_diff, ex, fm, ef);
  }
  neigh(flt(0, "20", "20000", 0, "440", 1)); neigh(flt(0, "-60", "12", 0, "0", 0)); neigh(flt(1, "20", "20000", 0, "440", 1)); neigh(flt(1, "0", "1000000", 0, "0", 0));
  /* 桁の多い字: コンパイラは 15 桁まで 10 進で計算する */
  K k = flt(1, "12345678.123456789", "12345700.0", "0.000000007", "12345678.123456789", 0); k.p.info = &k.i; printf("%s: min %.17g, snap(min) %.17g\n", k.name, k.i.v.f.min, onsa__snap(&k.p, k.i.v.f.min));
}
