/* wasm に入るのと同じ超越関数（std/math/soft.onsa）を生成 C にしたもの。C の libm と置き換えて、出力をビットで比べる */
#include "s_soft.c"
#define W1(f) float soft_##f(float x) { return soft__##f(x); }
W1(expf) W1(exp2f) W1(sinf) W1(cosf) W1(tanf) W1(tanhf) W1(logf)
float soft_powf(float x, float y) { return soft__powf(x, y); }
