#include <stdio.h>
typedef struct { float attack; float release; } Env;
static float env(float gate, Env e) { return gate * e.attack + e.release; }
int main(void) {
  printf("%g\n", env(1.0f, (Env){ .release = 0.2f, .attack = 0.05f }));  /* 順は任意 */
  printf("%g\n", env(1.0f, (Env){ .attack = 0.05f }));                     /* 残りは 0 */
  return 0;
}
