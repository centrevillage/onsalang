#pragma once
#include "onsa.h"
#if ONSA_ABI_VERSION != 1
#error "ern_export_reserved_names_c.h needs ONSA_ABI_VERSION 1"
#endif
#ifdef __cplusplus
extern "C" {
#endif

/* flow `export_reserved_names_c.register` */
#define ERN_REGISTER_SIZE      2   /* bytes of the fast region (spec §12.4) */
#define ERN_REGISTER_BULK_SIZE 0   /* bytes of the bulk region */
#define ERN_REGISTER_ALIGN     1
#define ERN_REGISTER_BULK_ALIGN 1
#define ERN_REGISTER_PARAM_COUNT 0

typedef struct ern_register ern_register;   /* the state (fast region); opaque */
typedef struct ern_register_params { uint8_t onsa_empty; } ern_register_params;

/* Memory is the caller's: `s` has ERN_REGISTER_SIZE bytes aligned to ERN_REGISTER_ALIGN.
 * `bulk` has ERN_REGISTER_BULK_SIZE bytes aligned to ERN_REGISTER_BULK_ALIGN (NULL allowed when size is 0).
 * Keep it at the same address for the state's lifetime. Do not share it or copy a state with bulk. */
/* 0: ok, 1: `init` panicked (panic = "poison" only), 2: required `bulk` is NULL.
 * On failure the state is left uninitialized: `process` returns 1 and `reset` does nothing until `init` succeeds (spec §14.2, S-27). */
int  ern_register_init(ern_register* s, void* bulk, float sample_rate);
void ern_register_reset(ern_register* s);   /* clears `_poisoned`; no effect on an uninitialized instance */
void ern_register_params_default(ern_register_params* p);
/* 0: ok, 1: poisoned or uninitialized, 2: overlapping buffers that are not an in-place pair (an in-place pair
 * is an input and an output of the same element type at the same pointer). On 1 and 2 all outputs are zero. */
int  ern_register_process(ern_register* s, const ern_register_params* p, const float* x, float* out, uint32_t frames);

uint32_t ern_double(uint32_t a);
uint32_t ern_case(uint32_t a, uint32_t b);

/* panic = "poison" (spec §9.2): a panic inside `process` zeroes the outputs, poisons the instance
 * (`process` returns 1 until `reset`); a panic inside an exported function returns a zero value and
 * ern_take_panic() reports it once. */
int ern_take_panic(void);

#ifdef __cplusplus
}
#endif
