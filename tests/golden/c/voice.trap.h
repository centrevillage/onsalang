#pragma once
#include "onsa.h"
#if ONSA_ABI_VERSION != 1
#error "voice_voice.h needs ONSA_ABI_VERSION 1"
#endif
#ifdef __cplusplus
extern "C" {
#endif

/* flow `voice.voice` */
#define VOICE_VOICE_SIZE      108   /* bytes of the fast region (spec §12.4) */
#define VOICE_VOICE_BULK_SIZE 0   /* bytes of the bulk region */
#define VOICE_VOICE_ALIGN     4
#define VOICE_VOICE_BULK_ALIGN 1
#define VOICE_VOICE_PARAM_COUNT 4
#define VOICE_VOICE_HOST_COUNT 0
#define VOICE_VOICE_EVENT_IN_COUNT 0
#define VOICE_VOICE_EVENT_OUT_KIND ONSA_EVENT_NONE
#define VOICE_VOICE_OUT_EVENTS_PER_FRAME 0

typedef struct voice_voice voice_voice;   /* the state (fast region); opaque */
typedef struct voice_voice_params { float f0; float vowel_f1; float vowel_f2; float gain; } voice_voice_params;

/* Memory is the caller's: `s` has VOICE_VOICE_SIZE bytes aligned to VOICE_VOICE_ALIGN.
 * `bulk` has VOICE_VOICE_BULK_SIZE bytes aligned to VOICE_VOICE_BULK_ALIGN (NULL allowed when size is 0).
 * Use character arrays (including struct or union members) or storage with no declared type (e.g. malloc).
 * Access bytes via character types, memcpy or assignment of a struct containing the array.
 * Keep it at the same address for the state's lifetime. Do not share it or copy a state with bulk. */
/* The state must not overlap the memory of any other argument (cfg, params, events, buffers). Not checked. */
/* While init, reset, process or free runs on a state, nothing else (the panic handler, an interrupt, another thread) may touch that state; latency may run beside reset and process. Not checked. */
/* 0: ok, 1: `init` panicked (panic = "poison" only).
 * The host must supply non-NULL `bulk` and `cfg` when required. This is not checked.
 * On failure the state is left uninitialized: `process` returns 1 and `reset` does nothing until `init` succeeds (spec §14.2, S-27). */
int  voice_voice_init(voice_voice* s, void* bulk, float sample_rate);
void voice_voice_reset(voice_voice* s);   /* back to the state after _init, keeping the params given (the defaults after a failure); no effect on an uninitialized instance */
void voice_voice_params_default(voice_voice_params* p);
/* 0: ok, 1: poisoned or uninitialized. On 1 all outputs are zero.
 * Host duties (unchecked): non-NULL `s`, supply `params` on changes, at least `frames` elements per sample buffer.
 * `params` may be NULL: the values given before; the defaults when none were given since _init, or since the _reset after a failure.
 * No overlap except between read-only arguments or an in-place input/output pair
 * with the same pointer and element type. Sample pointers may be NULL when `frames` is zero. */
int  voice_voice_process(voice_voice* s, const voice_voice_params* params, float* output, uint32_t frames);
extern const onsa_param_info voice_voice_param_info[];
extern const onsa_host_info voice_voice_host_info[];
extern const onsa_event_in_info voice_voice_event_in_info[];
int voice_voice_param_index(uint32_t number);
uint32_t voice_voice_latency(const voice_voice* s);

/* Convenience on targets with a heap. */
voice_voice* voice_voice_new(float sample_rate);   /* NULL when out of memory or `init` panicked */
void voice_voice_free(voice_voice* s);

/* flow `voice.echo` */
#define VOICE_ECHO_SIZE      384028   /* bytes of the fast region (spec §12.4) */
#define VOICE_ECHO_BULK_SIZE 0   /* bytes of the bulk region */
#define VOICE_ECHO_ALIGN     4
#define VOICE_ECHO_BULK_ALIGN 1
#define VOICE_ECHO_PARAM_COUNT 2
#define VOICE_ECHO_HOST_COUNT 0
#define VOICE_ECHO_EVENT_IN_COUNT 0
#define VOICE_ECHO_EVENT_OUT_KIND ONSA_EVENT_NONE
#define VOICE_ECHO_OUT_EVENTS_PER_FRAME 0

typedef struct voice_echo voice_echo;   /* the state (fast region); opaque */
typedef struct voice_echo_params { float time; float feedback; } voice_echo_params;

/* Memory is the caller's: `s` has VOICE_ECHO_SIZE bytes aligned to VOICE_ECHO_ALIGN.
 * `bulk` has VOICE_ECHO_BULK_SIZE bytes aligned to VOICE_ECHO_BULK_ALIGN (NULL allowed when size is 0).
 * Use character arrays (including struct or union members) or storage with no declared type (e.g. malloc).
 * Access bytes via character types, memcpy or assignment of a struct containing the array.
 * Keep it at the same address for the state's lifetime. Do not share it or copy a state with bulk. */
/* The state must not overlap the memory of any other argument (cfg, params, events, buffers). Not checked. */
/* While init, reset, process or free runs on a state, nothing else (the panic handler, an interrupt, another thread) may touch that state; latency may run beside reset and process. Not checked. */
/* 0: ok, 1: `init` panicked (panic = "poison" only).
 * The host must supply non-NULL `bulk` and `cfg` when required. This is not checked.
 * On failure the state is left uninitialized: `process` returns 1 and `reset` does nothing until `init` succeeds (spec §14.2, S-27). */
int  voice_echo_init(voice_echo* s, void* bulk, float sample_rate);
void voice_echo_reset(voice_echo* s);   /* back to the state after _init, keeping the params given (the defaults after a failure); no effect on an uninitialized instance */
void voice_echo_params_default(voice_echo_params* p);
/* 0: ok, 1: poisoned or uninitialized. On 1 all outputs are zero.
 * Host duties (unchecked): non-NULL `s`, supply `params` on changes, at least `frames` elements per sample buffer.
 * `params` may be NULL: the values given before; the defaults when none were given since _init, or since the _reset after a failure.
 * No overlap except between read-only arguments or an in-place input/output pair
 * with the same pointer and element type. Sample pointers may be NULL when `frames` is zero. */
int  voice_echo_process(voice_echo* s, const voice_echo_params* params, const float* input, float* output, uint32_t frames);
extern const onsa_param_info voice_echo_param_info[];
extern const onsa_host_info voice_echo_host_info[];
extern const onsa_event_in_info voice_echo_event_in_info[];
int voice_echo_param_index(uint32_t number);
uint32_t voice_echo_latency(const voice_echo* s);

/* Convenience on targets with a heap. */
voice_echo* voice_echo_new(float sample_rate);   /* NULL when out of memory or `init` panicked */
void voice_echo_free(voice_echo* s);

#ifdef __cplusplus
}
#endif
