#pragma once
#include "onsa.h"
#if ONSA_ABI_VERSION != 1
#error "echo_echo.h needs ONSA_ABI_VERSION 1"
#endif
#ifdef __cplusplus
extern "C" {
#endif

/* flow `echo.echo` */
#define ECHO_ECHO_SIZE      384024   /* bytes of the fast region (spec §12.4) */
#define ECHO_ECHO_BULK_SIZE 0   /* bytes of the bulk region */
#define ECHO_ECHO_ALIGN     4
#define ECHO_ECHO_BULK_ALIGN 1
#define ECHO_ECHO_PARAM_COUNT 2
#define ECHO_ECHO_HOST_COUNT 0
#define ECHO_ECHO_EVENT_IN_COUNT 0
#define ECHO_ECHO_EVENT_OUT_KIND ONSA_EVENT_NONE
#define ECHO_ECHO_OUT_EVENTS_PER_FRAME 0

typedef struct echo_echo echo_echo;   /* the state (fast region); opaque */
typedef struct echo_echo_params { float time; float feedback; } echo_echo_params;

/* Memory is the caller's: `s` has ECHO_ECHO_SIZE bytes aligned to ECHO_ECHO_ALIGN.
 * `bulk` has ECHO_ECHO_BULK_SIZE bytes aligned to ECHO_ECHO_BULK_ALIGN (NULL allowed when size is 0).
 * Keep it at the same address for the state's lifetime. Do not share it or copy a state with bulk. */
/* 0: ok, 1: `init` panicked (panic = "poison" only).
 * On failure the state is left uninitialized: `process` returns 1 and `reset` does nothing until `init` succeeds (spec §14.2, S-27). */
int  echo_echo_init(echo_echo* s, void* bulk, float sample_rate);
void echo_echo_reset(echo_echo* s);   /* clears `_poisoned`; no effect on an uninitialized instance */
void echo_echo_params_default(echo_echo_params* p);
/* 0: ok, 1: poisoned or uninitialized, 2: overlapping buffers that are not an in-place pair (an in-place pair
 * is an input and an output of the same element type at the same pointer). On 1 and 2 all outputs are zero. */
int  echo_echo_process(echo_echo* s, const echo_echo_params* params, const float* input, float* output, uint32_t frames);
extern const onsa_param_info echo_echo_param_info[];
extern const onsa_host_info echo_echo_host_info[];
extern const onsa_event_in_info echo_echo_event_in_info[];
int echo_echo_param_index(uint32_t number);
uint32_t echo_echo_latency(const echo_echo* s);

/* Convenience on targets with a heap. */
echo_echo* echo_echo_new(float sample_rate);   /* NULL when out of memory or `init` panicked */
void echo_echo_free(echo_echo* s);

/* panic = "poison" (spec §9.2): a panic inside `process` zeroes the outputs, poisons the instance
 * (`process` returns 1 until `reset`); a panic inside an exported function returns a zero value and
 * echo_take_panic() reports it once. */
int echo_take_panic(void);

#ifdef __cplusplus
}
#endif
