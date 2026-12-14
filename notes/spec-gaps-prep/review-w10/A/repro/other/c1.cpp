#include <cstdio>
struct Env { float attack = 0.01f; float release = 0.1f; };
float env(float gate, Env e) { return gate * e.attack + e.release; }
int main() {
  float a = env(1.0f, {.attack = 0.05f});                    // 指示付き初期化子、release は既定値
  float b = env(1.0f, {.attack = 0.05f, .release = 0.2f});
#ifdef REORDER
  float c = env(1.0f, {.release = 0.2f, .attack = 0.05f});   // 順の入れ替え
#endif
  std::printf("%g %g\n", a, b);
}
