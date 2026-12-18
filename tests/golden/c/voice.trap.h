#pragma once
#include "onsa.h"
#if ONSA_ABI_VERSION != 1
#error "voice_voice.h needs ONSA_ABI_VERSION 1"
#endif
#ifdef __cplusplus
extern "C" {
#endif

/* flow `voice.voice` */
#define VOICE_VOICE_SIZE      92   /* bytes of the fast region (spec §12.4) */
#define VOICE_VOICE_BULK_SIZE 0   /* bytes of the bulk region */
#define VOICE_VOICE_ALIGN     4
#define VOICE_VOICE_BULK_ALIGN 1
#define VOICE_VOICE_PARAM_COUNT 4

typedef struct voice_voice voice_voice;   /* the state (fast region); opaque */
typedef struct voice_voice_params { float f0; float vowel_f1; float vowel_f2; float gain; } voice_voice_params;

/* Memory is the caller's: `s` has VOICE_VOICE_SIZE bytes aligned to VOICE_VOICE_ALIGN.
 * `bulk` has VOICE_VOICE_BULK_SIZE bytes aligned to VOICE_VOICE_BULK_ALIGN (NULL allowed when size is 0).
 * Keep it at the same address for the state's lifetime. Do not share it or copy a state with bulk. */
/* 0: ok, 1: `init` panicked (panic = "poison" only), 2: required `bulk` is NULL.
 * On failure the state is left uninitialized: `process` returns 1 and `reset` does nothing until `init` succeeds (spec §14.2, S-27). */
int  voice_voice_init(voice_voice* s, void* bulk, float sample_rate);
void voice_voice_reset(voice_voice* s);   /* clears `_poisoned`; no effect on an uninitialized instance */
void voice_voice_params_default(voice_voice_params* p);
/* 0: ok, 1: poisoned or uninitialized, 2: overlapping buffers that are not an in-place pair (an in-place pair
 * is an input and an output of the same element type at the same pointer). On 1 and 2 all outputs are zero. */
int  voice_voice_process(voice_voice* s, const voice_voice_params* p, float* out, uint32_t frames);
extern const onsa_param_info voice_voice_param_info[4];

/* Convenience on targets with a heap. */
voice_voice* voice_voice_new(float sample_rate);   /* NULL when out of memory or `init` panicked */
void voice_voice_free(voice_voice* s);

/* flow `voice.echo` */
#define VOICE_ECHO_SIZE      384024   /* bytes of the fast region (spec §12.4) */
#define VOICE_ECHO_BULK_SIZE 0   /* bytes of the bulk region */
#define VOICE_ECHO_ALIGN     4
#define VOICE_ECHO_BULK_ALIGN 1
#define VOICE_ECHO_PARAM_COUNT 2

typedef struct voice_echo voice_echo;   /* the state (fast region); opaque */
typedef struct voice_echo_params { float time; float feedback; } voice_echo_params;

/* Memory is the caller's: `s` has VOICE_ECHO_SIZE bytes aligned to VOICE_ECHO_ALIGN.
 * `bulk` has VOICE_ECHO_BULK_SIZE bytes aligned to VOICE_ECHO_BULK_ALIGN (NULL allowed when size is 0).
 * Keep it at the same address for the state's lifetime. Do not share it or copy a state with bulk. */
/* 0: ok, 1: `init` panicked (panic = "poison" only), 2: required `bulk` is NULL.
 * On failure the state is left uninitialized: `process` returns 1 and `reset` does nothing until `init` succeeds (spec §14.2, S-27). */
int  voice_echo_init(voice_echo* s, void* bulk, float sample_rate);
void voice_echo_reset(voice_echo* s);   /* clears `_poisoned`; no effect on an uninitialized instance */
void voice_echo_params_default(voice_echo_params* p);
/* 0: ok, 1: poisoned or uninitialized, 2: overlapping buffers that are not an in-place pair (an in-place pair
 * is an input and an output of the same element type at the same pointer). On 1 and 2 all outputs are zero. */
int  voice_echo_process(voice_echo* s, const voice_echo_params* p, const float* x, float* out, uint32_t frames);
extern const onsa_param_info voice_echo_param_info[2];

/* Convenience on targets with a heap. */
voice_echo* voice_echo_new(float sample_rate);   /* NULL when out of memory or `init` panicked */
void voice_echo_free(voice_echo* s);

#ifdef __cplusplus
}
#endif
