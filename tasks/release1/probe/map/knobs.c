#include "knobs.h"
static void steps(K k) {           /* 段の値を写して戻す（規則 5 なし / あり）。ホストの k / stepCount も */
  double n = k.p.last; long d = 0, f = 0, hd = 0, hf = 0, ig = 0, igd = 0, tot = 0; double ex = -1, a_clap = host(&k, road(&k, onsa__bounds((k.p.info = &k.i, &k.p)).min));
  for (double i = 0; i <= n; i++) {
    double v = pt(&k, i); if (k.ids && road(&k, v) != v) continue; tot++;
    double t = to_t(&k, v);
    d += from_t(&k, t) != v; if (from_t(&k, (float)t) != v) { if (!f) ex = v; f++; }
    if (n && !onsa__bounds(&k.p).log) { hd += from_t(&k, i / n) != v; hf += from_t(&k, (float)(i / n)) != v; }
    if (i < n) { double w = pt(&k, i + 1); if (!k.ids || road(&k, w) == w) { if (w != v && recv(&k, to_t(&k, w), v) != w) ig++; if (w != v && from_t(&k, to_t(&k, w)) != w) igd++; } }
  }
  printf("%-34s 区間 %.0f: 戻らない段 倍精度 %ld 単精度 %ld（初め %.9g）/ k÷stepCount 倍 %ld 単 %ld / 規則 5 で隣の段へ動けない %ld（規則 5 なし %ld）%s\n", k.name, n, d, f, ex, hd, hf, ig, igd, a_clap != A(&k) ? "  CLAP の下端と違う" : "");
}
int main(void) {
  static const uint32_t e3[] = { 0, 3, 1 }, sparse[] = { 5, 100, 1000 }, four[] = { 0x53415721u, 0x53515221u, 0x53415722u };
  puts("[1] 段のあるつまみ");
  steps(flt(0, "0", "127", "10", "0", 0)); steps(flt(0, "20", "20000", "100", "20", 0)); steps(flt(0, "-60", "12", "0.1", "0", 0)); steps(flt(0, "0", "1", "0.001", "0", 0));
  steps(flt(1, "-60", "12", "0.1", "0", 0)); steps(num(ONSA_PARAM_I32, -2147483647 - 1, 2147483647, 256, 0, 0)); steps(num(ONSA_PARAM_U32, 0, 16777216, 1, 0, 0)); steps(num(ONSA_PARAM_U32, 4000000000u, 4000000010u, 3, 4000000000u, 0));
  steps(boolean()); steps(enumeration(e3, 3, 0)); steps(enumeration(sparse, 3, 5));
  steps(flt(0, "0", "1", "2", "0.5", 0)); steps(flt(0, "20", "20000", "30000", "100", 1));
  puts("[2] log と step（または整数）");
  steps(num(ONSA_PARAM_U16, 1, 65535, 1, 1, 1)); steps(num(ONSA_PARAM_U32, 1, 1000000, 1, 1, 1)); steps(num(ONSA_PARAM_U32, 1, 16777216, 1, 1, 1));
  steps(flt(0, "20", "20000", "1", "20", 1)); steps(flt(0, "20", "20000", "0.1", "20", 1)); steps(flt(0, "20", "20000", "0.01", "20", 1)); steps(flt(1, "20", "20000", "0.01", "20", 1)); steps(flt(1, "20", "20000", "0.002", "20", 1)); steps(flt(1, "0.001", "10", "0.001", "1", 1));
  puts("[3] 2^24 を越える区間（stepCount は 0）");
  steps(flt(1, "0", "1000000", "0.01", "0", 0)); steps(flt(1, "0", "600", "0.00001", "0", 0)); steps(flt(1, "0", "48000000", "1", "0", 0)); steps(flt(1, "20", "20000", "0.001", "20", 0));
  puts("[4] 連続のつまみ: 今の値から、ホストが倍精度の t で少し動かす");
  struct { K k; double cur, to; } c[] = {
    { flt(1, "0", "1000000", 0, "0", 0), 500000, 500000.01 }, { flt(1, "0", "1000000", 0, "0", 0), 999999.99, 1000000 }, { flt(1, "0", "86400", 0, "0", 0), 43200, 43200.001 }, { flt(1, "20", "20000", 0, "440", 1), 440, 440.00001 },
    { flt(0, "20", "20000", 0, "440", 1), 19999.998046875, 20000 }, { flt(0, "20", "20000", 0, "440", 1), nextafterf(440, 441), 440 }, { flt(1, "20", "20000", 0, "440", 1), 440.00002, 440 }, { flt(1, "20", "20000", 0, "440", 1), 440.00002, 440.00001 } };
  for (unsigned i = 0; i < sizeof c / sizeof *c; i++) { double t = to_t(&c[i].k, c[i].to), r = recv(&c[i].k, t, c[i].cur);
    printf("%-24s 今 %.12g、ホストが %.12g（t=%.17g）を送る -> %.12g %s（規則 5 なしなら %.12g）\n", c[i].k.name, c[i].cur, c[i].to, t, r, r == c[i].cur ? "無視" : "", from_t(&c[i].k, t)); }
  /* 数: log の F32 の、隣どうしで t が単精度で重なる組 */
  K l = flt(0, "20", "20000", 0, "440", 1); long n = 0, dup = 0; int run = 0, best = 0;
  for (float x = 20; x < 20000; x = nextafterf(x, 1e9f)) { n++; if ((float)to_t(&l, x) == (float)to_t(&l, nextafterf(x, 1e9f))) { dup++; if (++run > best) best = run; } else run = 0; }
  printf("F32 log 20..20000: 隣の値と t が単精度で重なる組 %ld / %ld、続く長さの最大 %d\n", dup, n, best + 1);
  puts("[5] enum の stepCount の読み");
  for (int s = 2; s <= 3; s++) { K e = enumeration(e3, 3, 0); printf("ids {0,3,1}, stepCount %d:", s); for (int i = 0; i <= s; i++) printf(" t=%d/%d->%g", i, s, from_t(&e, (float)i / s)); puts(""); }
  K a = enumeration(four, 3, four[0]); printf("AU: enum %s: Float32 にすると", a.name); for (int i = 0; i < 3; i++) printf(" %u->%.0f", four[i], (double)(float)four[i]); puts("");
}
