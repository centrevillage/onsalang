/* 手書きの C の状態（ref.c） */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "survey_survey.h"

typedef struct { uint32_t w; float buf[4096]; } ref_ring;
typedef struct { float sr, a, y, ph; uint32_t tick; } ref_down;
typedef struct { uint32_t w; float buf[48001]; } ref_vd;
typedef struct { uint32_t n; float v; } ref_hold;
typedef struct { int unused; } ref_clip;
typedef struct { float sr, th[8], ph[8], y[8], e[8]; bool was[8]; } ref_pargate;
typedef struct { float sr, g[8], y[8]; } ref_pardup;
typedef struct { int unused; } ref_gain;

void ref_ring_init(ref_ring* s, float sr);
void ref_ring_process(ref_ring* s, const float* in, float* out, uint32_t n);
void ref_down_init(ref_down* s, float sr);
void ref_down_process(ref_down* s, const survey_down_params* p, const float* in, float* out, uint32_t n);
void ref_vd_init(ref_vd* s, float sr);
void ref_vd_process(ref_vd* s, const survey_vd_params* p, const float* in, float* out, uint32_t n);
void ref_hold_init(ref_hold* s, float sr);
void ref_hold_process(ref_hold* s, const survey_hold_params* p, const float* in, float* out, uint32_t n);
void ref_clip_init(ref_clip* s, float sr);
void ref_clip_process(ref_clip* s, const survey_clip_params* p, const float* in, float* out, uint32_t n);
void ref_pargate_init(ref_pargate* s, float sr);
void ref_pargate_process(ref_pargate* s, const survey_pargate_params* p, const float* in, float* out, uint32_t n);
void ref_pardup_init(ref_pardup* s, float sr);
void ref_pardup_process(ref_pardup* s, const survey_pardup_params* p, const float* in, float* out, uint32_t n);
void ref_gain_init(ref_gain* s, float sr);
void ref_gain_process(ref_gain* s, const survey_gain_params* p, const float* in, float* out, uint32_t n);