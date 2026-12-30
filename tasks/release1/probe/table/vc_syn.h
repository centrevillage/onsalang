#pragma once
#include "onsa_flow_part.h"
#ifdef __cplusplus
extern "C" {
#endif
#define VC_VOICE_SIZE 8
#define VC_VOICE_ALIGN 4
#define VC_VOICE_PARAMS_SIZE 4
#define VC_VOICE_PARAMS_ALIGN 4
#define VC_VOICE_EVENT_SIZE 0
#define VC_VOICE_EVENT_ALIGN 1
#define VC_ECHO_SIZE 64000
#define VC_ECHO_ALIGN 4
#define VC_FLOW_COUNT 2
#define VC_FLOWS(X) X(vc_voice, VC_VOICE) X(vc_echo, VC_ECHO)
extern const onsa_flow vc_voice_flow;
extern const onsa_flow vc_echo_flow;
double vc_voice_param_snap(uint32_t index, double value);
double vc_voice_param_to_unit(uint32_t index, double value);
double vc_voice_param_from_unit(uint32_t index, double unit, double current);  /* current: NaN for none */
double vc_voice_param_get(const void* params, uint32_t index);
void vc_voice_param_set(void* params, uint32_t index, double value);
#ifdef __cplusplus
}
#endif
