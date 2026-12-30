// flow の名前を知らない、機器の側のアダプタの見本。状態は静的に置く
#include <math.h>
#include "onsa_flows.h"
#define FIRST(p, P) p##_flow
#define STATE(p, P) alignas(P##_ALIGN) static unsigned char state[P##_SIZE]; alignas(8) static unsigned char params[P##_PARAMS_SIZE];
ONSA_FLOWS(STATE)
static const onsa_flow& flow = ONSA_FLOWS(FIRST);
static void callback(const float* const* in, float** out, size_t n) {
  (void)in; void* const o[] = { out[0] };
  onsa_call c = {}; c.params = params; c.frames = (uint32_t)n; c.out = o;
  flow.process(state, &c);
}
int main() {
  static float l[48]; float* out[] = { l };
  if (flow.abi != ONSA_ABI_VERSION || flow.table_size < sizeof(onsa_flow)) return 2;
  flow.params_default(params);
#define PARAM(p, P) p##_param_set(params, 0, p##_param_from_unit(0, adc, NAN)); if (p##_param_get(params, 0) != (double)0.3f) return 4; \
  p##_param_set(params, 0, 0.5);
  const double adc = 0.31;
  ONSA_FLOWS(PARAM)
  if (flow.init(state, nullptr, nullptr, 48000.0f)) return 1;
  callback(nullptr, out, 48);
  return l[0] == -0.25f ? 0 : 3;
}
