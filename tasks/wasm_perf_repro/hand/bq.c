/* sv の biquad_struct を手で書いた形。小さな集成体の受け渡しだけを変え、.wasm にして比べる（他は同じ）。
 *   MODE 0: 番地で渡し、番地に返す（今の後端の形。写しは 8 バイトずつ）  1: 同じ形で写しを 4 バイトずつ
 *   MODE 4: 3 に加えて、状態をサンプルの輪の外で読み書きする
 *   MODE 2: 多値で受け渡し、関数は分けたまま（エンジンの展開に任せる）  3: 全て自前で展開 */
#include "../tools/soft_map.h"
#include <stdint.h>
typedef struct { float x1, x2, y1, y2; } S;
typedef struct { float b0, b1, b2, a1, a2; } C;
typedef struct { float sr; C c; S s; uint32_t f; } St;
#define NI __attribute__((noinline))
#define EX(n) __attribute__((export_name(n)))
#define Y(S_) (c->b0 * x + c->b1 * S_ x1 + c->b2 * S_ x2 - c->a1 * S_ y1 - c->a2 * S_ y2)
#if MODE <= 1
#if MODE == 0
#define CP(d, r) __builtin_memcpy(d, r, 16)
#else
#define CP(d, r) do { volatile float* D = (volatile float*)(d); const volatile float* R = (const volatile float*)(r); for (int i = 0; i < 4; i++) D[i] = R[i]; } while (0)
#endif
NI static void step(S* o, const S* s, const C* c, float x) { float y = Y(s->); o->x1 = x; o->x2 = s->x1; o->y1 = y; o->y2 = s->y1; __asm__("" : : "r"(o) : "memory"); }
NI static float tick(St* t, float x) { S p, n; CP(&p, &t->s); __asm__("" : : "r"(&p) : "memory"); step(&n, &p, &t->c, x); __asm__("" : : "r"(&n) : "memory"); CP(&t->s, &n); __asm__("" : : : "memory"); return n.y1; }
#elif MODE == 2
NI static S step(S s, const C* c, float x) { float y = Y(s.); return (S){ x, s.x1, y, s.y1 }; }
NI static float tick(St* t, float x) { S n = step(t->s, &t->c, x); t->s = n; return n.y1; }
#else
static inline __attribute__((always_inline)) S step(S s, const C* c, float x) { float y = Y(s.); return (S){ x, s.x1, y, s.y1 }; }
static inline __attribute__((always_inline)) float tick(St* t, float x) { S n = step(t->s, &t->c, x); t->s = n; return n.y1; }
#endif
EX("sv_biquad_struct_init") int init(St* t, void* bulk, float sr) { (void)bulk; t->sr = sr; t->s = (S){0}; return 0; }
EX("sv_biquad_struct_process") int process(St* t, const float* p, const float* in, float* out, uint32_t n) {
  float w = 6.2831855f * p[0] / t->sr, al = sinf(w) / (2.0f * p[1]), cw = cosf(w), a0 = 1.0f + al;
  t->c = (C){ (1.0f - cw) * 0.5f / a0, (1.0f - cw) / a0, (1.0f - cw) * 0.5f / a0, -2.0f * cw / a0, (1.0f - al) / a0 };
#if MODE == 4
  S s = t->s; C k = t->c; const C* c = &k;
  for (uint32_t i = 0; i < n; i++) { s = step(s, c, in[i]); out[i] = s.y1; }
  t->s = s; return 0;
#endif
  for (uint32_t i = 0; i < n; i++) { float y = tick(t, in[i]); __asm__("" : : : "memory"); out[i] = y; }
  return 0;
}
