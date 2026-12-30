/* Copyright (c) 2026 centrevillage
 * SPDX-License-Identifier: MIT-0 */
/* onsa__runtime.h — the internal runtime of the code `onsa build` generates
 * (spec §13.4, §14.2, S-53, S-54).
 *
 * Only the generated `.c` reads this header; a host reads the public `onsa.h`
 * through the header of a package. Everything here is local to the unit: the
 * header is include-only and the generated translation unit is
 * self-contained. The numerics reproduce the reference semantics of the Onsa
 * interpreter bit for bit (spec §3.4, §13.4, S-25): checked integer
 * arithmetic panics, `round` is half-to-even, `min` / `max` propagate NaN and
 * order signed zeros, `fmod` is C `fmod`.
 *
 * Panic (spec §9.2): the generated file defines one of ONSA__PANIC_POISON,
 * ONSA__PANIC_TRAP, ONSA__PANIC_RESET or ONSA__PANIC_HALT before including this
 * header (the target's `panic` setting); the default is ONSA__PANIC_TRAP. A
 * host may define ONSA_PANIC_HANDLER to a function `void f(const char* msg,
 * const char* file, uint32_t line)` that is called first.
 *
 * The defines a host may give (spec §13.4): ONSA_FP_CONTRACT_OFF (GCC in a GNU
 * mode, with -ffp-contract=off), ONSA_ALLOW_INEXACT_FP (no check of the
 * floating-point flags, and no bit-exact result), ONSA_NO_TLS (no thread-local
 * storage), ONSA_PANIC_HANDLER.
 */
#ifndef ONSA__RUNTIME_H
#define ONSA__RUNTIME_H

#include "onsa.h"

#include <float.h>
#include <math.h>
#include <string.h>

/* ---- constants of the compiler (plan D-15) -------------------------------
 * The values every backend shares live in the compiler's Core; the C backend writes
 * them in place of the marker line below when it writes this file. */
/* @onsa-core-constants@ */
#if !defined(ONSA__NAN_BITS_F32) || !defined(ONSA__NAN_BITS_F64)
#error "onsa__runtime.h is written by the Onsa compiler; include the file `onsa build` wrote"
#endif

/* ---- the floating-point flags (spec §13.4, S-54) --------------------------
 * The flags that the generated code needs and that a compiler can be seen not
 * to keep stop the compile. ONSA_ALLOW_INEXACT_FP removes every check: the
 * build then has no bit-exact result (spec §13.4). */
#if !defined(ONSA_ALLOW_INEXACT_FP)
#if defined(__GNUC__) && !defined(__clang__) && !defined(__STRICT_ANSI__) && !defined(ONSA_FP_CONTRACT_OFF)
#error "Onsa: GCC in a GNU mode contracts a * b + c into a fused multiply-add; compile in an ISO mode (-std=c11), or pass -ffp-contract=off and define ONSA_FP_CONTRACT_OFF (spec 13.4)"
#endif
#if defined(__FAST_MATH__)
#error "Onsa: -ffast-math (or -Ofast) changes the floating-point results; compile with -fno-fast-math (spec 13.4)"
#endif
#if defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__
#error "Onsa: -ffinite-math-only assumes that no value is a NaN or an infinity; compile with -fno-finite-math-only (spec 13.4)"
#endif
#if defined(_M_FP_FAST)
#error "Onsa: /fp:fast changes the floating-point results; compile with /fp:strict (spec 13.4)"
#endif
#if defined(FLT_EVAL_METHOD) && FLT_EVAL_METHOD != 0
#error "Onsa: FLT_EVAL_METHOD is not 0 (an extended precision, as on the x87); use the SSE registers (-msse2 -mfpmath=sse) (spec 13.4)"
#endif
#endif

/* No contraction (spec §13.4). The STDC form is written for the compilers
 * that know it: GCC ignores it (and warns), and the flags and the checks
 * above hold GCC. */
#if defined(_MSC_VER) && !defined(__clang__)
#pragma fp_contract(off)
#elif defined(__clang__) || !defined(__GNUC__)
#pragma STDC FP_CONTRACT OFF
#endif

/* `@fp(relaxed)` (spec §15.5, S-54, S-287): a function given it may contract,
 * and with Clang reassociate; nothing else. ONSA__FP_RELAXED_FN goes before its
 * definition and ONSA__FP_RELAXED_BODY opens its body. GCC is given the
 * contraction only (S-207). Clang contracts within one expression only, so a
 * strict product inlined into a relaxed body is not fused (S-1601). */
#if defined(__clang__)
#define ONSA__FP_RELAXED_FN
#define ONSA__FP_RELAXED_BODY _Pragma("clang fp contract(on) reassociate(on)")
#elif defined(__GNUC__)
#define ONSA__FP_RELAXED_FN __attribute__((optimize("fp-contract=fast")))
#define ONSA__FP_RELAXED_BODY
#else
#define ONSA__FP_RELAXED_FN
#define ONSA__FP_RELAXED_BODY
#endif

/* ---- the C dialect ------------------------------------------------------- */
#if defined(_MSC_VER) && !defined(__clang__)
#define ONSA__STATIC_ASSERT(cond, msg) typedef char onsa__static_assert_##__LINE__[(cond) ? 1 : -1]
#else
#define ONSA__STATIC_ASSERT(cond, msg) _Static_assert(cond, msg)
#endif

/* §13.4: conversion to signed keeps the low N bits, in two's complement. */
ONSA__STATIC_ASSERT((int8_t)UINT8_MAX == -1 && (int8_t)UINT8_C(0x80) == INT8_MIN &&
                    (int8_t)INT16_C(0x17f) == 127, "Onsa requires modulo 2^8 conversion to int8_t");
ONSA__STATIC_ASSERT((int16_t)UINT16_MAX == -1 && (int16_t)UINT16_C(0x8000) == INT16_MIN &&
                    (int16_t)INT32_C(0x18000) == INT16_MIN,
                    "Onsa requires modulo 2^16 conversion to int16_t");
ONSA__STATIC_ASSERT((int32_t)UINT32_MAX == -1 && (int32_t)UINT32_C(0x80000000) == INT32_MIN &&
                    (int32_t)INT64_C(0x180000000) == INT32_MIN,
                    "Onsa requires modulo 2^32 conversion to int32_t");
ONSA__STATIC_ASSERT((int64_t)UINT64_MAX == -1 && (int64_t)UINT64_C(0x8000000000000000) == INT64_MIN,
                    "Onsa requires modulo 2^64 conversion to int64_t");

#if defined(_MSC_VER) && !defined(__clang__)
#define ONSA__NORETURN __declspec(noreturn)
#define ONSA__NOINLINE __declspec(noinline)
#else
#define ONSA__NORETURN _Noreturn
#if defined(__GNUC__) || defined(__clang__)
#define ONSA__NOINLINE __attribute__((noinline))
/* Use only on noinline functions so the compiler cannot carry an inlined
 * callee's restrict assumptions past the end of the call (GCC PR128818).
 * For suspected compiler bugs, build with -DONSA__RESTRICT= to omit the
 * qualifier (for diagnosis only, outside the public API). */
#ifndef ONSA__RESTRICT
#define ONSA__RESTRICT restrict
#endif
#else
#define ONSA__NOINLINE
#endif
#endif
#ifndef ONSA__RESTRICT
#define ONSA__RESTRICT
#endif
#if defined(__GNUC__) || defined(__clang__)
#define ONSA__UNUSED __attribute__((unused))
/* Keep host and generated accesses in order across the call.
 * This compiler fence does not change C's effective type rules. */
#define ONSA__FENCE(p) __asm__ volatile("" : : "r"(p) : "memory")
#else
#define ONSA__UNUSED
#define ONSA__FENCE(p) ((void)0)
#endif
/* Every helper and every generated internal function is `static inline`; the
 * unused attribute keeps instantiated-but-unused helpers warning-free. */
#define ONSA__INLINE static inline ONSA__UNUSED

#if defined(_MSC_VER) && !defined(__clang__)
#define ONSA__ALIGNOF(t) __alignof(t)
#else
#define ONSA__ALIGNOF(t) _Alignof(t)
#endif

/* Thread-local storage for the poison mechanism (T4-4). Define ONSA_NO_TLS on
 * targets without TLS (bare metal): the slot is then a plain static, which is
 * fine as long as export wrappers of one package never run concurrently. */
#if defined(ONSA_NO_TLS)
#define ONSA__THREAD_LOCAL
#elif defined(_MSC_VER) && !defined(__clang__)
#define ONSA__THREAD_LOCAL __declspec(thread)
#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
#define ONSA__THREAD_LOCAL _Thread_local
#else
#define ONSA__THREAD_LOCAL
#endif

/* The unit value `()`; functions returning it are `void`. */
typedef struct onsa__unit {
  uint8_t onsa__empty;
} onsa__unit;

/* ---- floating-point environment (§15.5, S-105, S-111) -------------------
 * Select by the C compiler's target. Keep accrued flags on entry and restore
 * them too on exit. ARM32 and x86 have a single control/status register. */
#if defined(__x86_64__) || defined(__i386__) || defined(_M_X64) || defined(_M_IX86)
#include <xmmintrin.h>
typedef uint32_t onsa__fp_state;
ONSA__INLINE void onsa__fp_save(onsa__fp_state* s) {
  *s = _mm_getcsr();
  uint32_t x = (*s & ~0xe040u) | 0x1f80u; /* nearest, FTZ/DAZ off, all exceptions masked */
#ifdef ONSA__FP_FTZ
  x |= 0x8040u; /* FTZ and DAZ */
#endif
  if (x != *s) _mm_setcsr(x);
}
ONSA__INLINE void onsa__fp_restore(const onsa__fp_state* s) {
  if (_mm_getcsr() != *s) _mm_setcsr(*s);
}

#elif defined(__aarch64__) || defined(_M_ARM64) || (defined(__arm__) && defined(__ARM_FP))
/* RMode = nearest, traps disabled, FZ according to the profile. */
#define ONSA__FP_ARM_CLEAR ((3u << 22) | 0x9f00u | (1u << 24))
#ifdef ONSA__FP_FTZ
#define ONSA__FP_ARM_FZ (1u << 24)
#else
#define ONSA__FP_ARM_FZ 0u
#endif

#if defined(__aarch64__) || defined(_M_ARM64)
#if defined(_MSC_VER)
#include <intrin.h>
#define ONSA__FPCR 0x5a20 /* S3_3_C4_C4_0 */
#define ONSA__FPSR 0x5a21 /* S3_3_C4_C4_1 */
#define ONSA__FP_READ(r, x) ((x) = (uint64_t)_ReadStatusReg(ONSA__##r))
#define ONSA__FP_WRITE(r, x) _WriteStatusReg(ONSA__##r, (int64_t)(x))
#else
#define ONSA__FP_READ(r, x) __asm__ volatile("mrs %0, " #r : "=r"(x) :: "memory")
#define ONSA__FP_WRITE(r, x) __asm__ volatile("msr " #r ", %0" :: "r"(x) : "memory")
#endif
typedef struct { uint64_t fpcr, fpsr; } onsa__fp_state;
ONSA__INLINE void onsa__fp_save(onsa__fp_state* s) {
  ONSA__FP_READ(FPCR, s->fpcr);
  ONSA__FP_READ(FPSR, s->fpsr);
  /* Clear FIZ and AH as well, for the standard handling of tiny results. */
  uint64_t x = (s->fpcr & ~(uint64_t)(ONSA__FP_ARM_CLEAR | 3u)) | ONSA__FP_ARM_FZ;
  if (x != s->fpcr) ONSA__FP_WRITE(FPCR, x);
}
ONSA__INLINE void onsa__fp_restore(const onsa__fp_state* s) {
  uint64_t x;
  ONSA__FP_READ(FPCR, x);
  if (x != s->fpcr) ONSA__FP_WRITE(FPCR, s->fpcr);
  ONSA__FP_READ(FPSR, x);
  if (x != s->fpsr) ONSA__FP_WRITE(FPSR, s->fpsr);
}
#else
typedef uint32_t onsa__fp_state;
ONSA__INLINE void onsa__fp_save(onsa__fp_state* s) {
  __asm__ volatile("vmrs %0, fpscr" : "=r"(*s) :: "memory");
  uint32_t x = (*s & ~ONSA__FP_ARM_CLEAR) | ONSA__FP_ARM_FZ;
  if (x != *s) __asm__ volatile("vmsr fpscr, %0" :: "r"(x) : "memory");
}
ONSA__INLINE void onsa__fp_restore(const onsa__fp_state* s) {
  uint32_t x;
  __asm__ volatile("vmrs %0, fpscr" : "=r"(x) :: "memory");
  if (x != *s) __asm__ volatile("vmsr fpscr, %0" :: "r"(*s) : "memory");
}
#endif

#elif defined(__arm__)
#ifdef ONSA__FP_FTZ
#error "Onsa: ARM FPU is not enabled for strict-ftz; pass -mcpu and -mfpu with -mfloat-abi=hard or -mfloat-abi=softfp, or use fp = \"strict\" (spec 15.5)"
#endif
typedef uint8_t onsa__fp_state;
ONSA__INLINE void onsa__fp_save(onsa__fp_state* s) { (void)s; }
ONSA__INLINE void onsa__fp_restore(const onsa__fp_state* s) { (void)s; }
#else
#ifdef ONSA__FP_FTZ
#error "Onsa: strict-ftz requires x86 or ARM"
#endif
#include <fenv.h>
typedef fenv_t onsa__fp_state;
ONSA__INLINE void onsa__fp_save(onsa__fp_state* s) {
  feholdexcept(s);
  if (fegetround() != FE_TONEAREST) fesetround(FE_TONEAREST);
}
ONSA__INLINE void onsa__fp_restore(const onsa__fp_state* s) {
  fesetenv(s);
}
#endif

/* Even a noinline call can move across register accesses if the compiler
 * sees that it is pure (unity builds, LTO). Tie its inputs and result to
 * the environment changes. MSVC uses /fp:strict (§13.4). */
#if defined(__GNUC__) || defined(__clang__)
#define ONSA__FP_VALUE(x) __asm__ volatile("" : "+m"(x) : : "memory")
#else
#define ONSA__FP_VALUE(x) ((void)0)
#endif

typedef struct onsa__fpenv {
  onsa__fp_state v;
#ifdef ONSA_PANIC_HANDLER
  struct onsa__fpenv* prev;
#endif
} onsa__fpenv;

#ifdef ONSA_PANIC_HANDLER
static ONSA__THREAD_LOCAL onsa__fpenv* onsa__fp_cur;
#endif
ONSA__INLINE void onsa__fp_enter(onsa__fpenv* s) {
  onsa__fp_save(&s->v);
#ifdef ONSA_PANIC_HANDLER
  s->prev = onsa__fp_cur;
  onsa__fp_cur = s;
#endif
}
ONSA__INLINE void onsa__fp_leave(const onsa__fpenv* s) {
  onsa__fp_restore(&s->v);
#ifdef ONSA_PANIC_HANDLER
  onsa__fp_cur = s->prev;
#endif
}

/* ---- panic (spec §9.2) --------------------------------------------------- */
#ifndef ONSA__MSG
#define ONSA__MSG(s) s
#endif

#ifdef ONSA_PANIC_HANDLER
void ONSA_PANIC_HANDLER(const char* msg, const char* file, uint32_t line);
#endif

ONSA__INLINE void onsa__panic_handler(const char* msg, const char* file, uint32_t line) {
#ifdef ONSA_PANIC_HANDLER
  if (onsa__fp_cur) onsa__fp_leave(onsa__fp_cur);
  ONSA_PANIC_HANDLER(msg, file, line);
#else
  (void)msg; (void)file; (void)line;
#endif
}

#if defined(ONSA__PANIC_POISON)
/* poison (spec §9.2, T4-4): every export wrapper does `setjmp` into a
 * wrapper-local `jmp_buf` (S-26) and publishes it with onsa__jmp_set; a
 * panic `longjmp`s there, the wrapper zeroes its outputs and poisons the
 * instance (process returns 1). Outside any wrapper a panic traps. The slot
 * is per translation unit; wrappers are never re-entered. */
#include <setjmp.h>
/* S-1454: skip saving the signal mask where Darwin's <setjmp.h> declares the pair. */
#if defined(__APPLE__) && defined(__MACH__) && !defined(_ANSI_SOURCE)
#define ONSA__SETJMP _setjmp
#define ONSA__LONGJMP _longjmp
#else
#define ONSA__SETJMP setjmp
#define ONSA__LONGJMP longjmp
#endif
#if defined(__APPLE__) && defined(__MACH__) && !defined(ONSA_NO_TLS)
/* Darwin allocates TLS on first access to a loaded bundle on the audio thread. */
#include <pthread.h>
static pthread_key_t onsa__jmp_key;
/* 0 when the process has no key left (PTHREAD_KEYS_MAX is 512; _Thread_local takes a key too, and dyld aborts
 * without one): the package runs, and only a panic traps as it does outside a wrapper. */
static int onsa__jmp_keyed;
__attribute__((constructor)) static void onsa__jmp_init(void) {
  onsa__jmp_keyed = pthread_key_create(&onsa__jmp_key, NULL) == 0;
}
__attribute__((destructor)) static void onsa__jmp_destroy(void) {
  if (onsa__jmp_keyed) pthread_key_delete(onsa__jmp_key);
}
ONSA__INLINE jmp_buf* onsa__jmp_get(void) {
  return onsa__jmp_keyed ? (jmp_buf*)pthread_getspecific(onsa__jmp_key) : NULL;
}
ONSA__INLINE void onsa__jmp_set(jmp_buf* p) {
  if (onsa__jmp_keyed) pthread_setspecific(onsa__jmp_key, p);
}
#else
static ONSA__THREAD_LOCAL jmp_buf* onsa__current_jmp ONSA__UNUSED = NULL;
ONSA__INLINE jmp_buf* onsa__jmp_get(void) { return onsa__current_jmp; }
ONSA__INLINE void onsa__jmp_set(jmp_buf* p) { onsa__current_jmp = p; }
#endif
ONSA__NORETURN ONSA__INLINE void onsa__panic(const char* msg, const char* file, uint32_t line) {
  onsa__panic_handler(msg, file, line);
  jmp_buf* onsa__target = onsa__jmp_get();
  if (onsa__target) ONSA__LONGJMP(*onsa__target, 1);
#if defined(_MSC_VER) && !defined(__clang__)
  __debugbreak();
  for (;;) {
  }
#else
  __builtin_trap();
#endif
}
#elif defined(ONSA__PANIC_RESET)
ONSA__NORETURN void onsa_reset_hook(void); /* provided by the firmware */
ONSA__NORETURN ONSA__INLINE void onsa__panic(const char* msg, const char* file, uint32_t line) {
  onsa__panic_handler(msg, file, line);
  onsa_reset_hook();
}
#elif defined(ONSA__PANIC_HALT)
ONSA__NORETURN ONSA__INLINE void onsa__panic(const char* msg, const char* file, uint32_t line) {
  onsa__panic_handler(msg, file, line);
  for (;;) {
  }
}
#else /* ONSA__PANIC_TRAP (default) */
ONSA__NORETURN ONSA__INLINE void onsa__panic(const char* msg, const char* file, uint32_t line) {
  onsa__panic_handler(msg, file, line);
#if defined(_MSC_VER) && !defined(__clang__)
  __debugbreak();
  for (;;) {
  }
#else
  __builtin_trap();
#endif
}
#endif

/* ---- bounds checks (spec §9.2) ------------------------------------------- */
ONSA__INLINE uint32_t onsa__idx(uint32_t i, uint32_t n, const char* file, uint32_t line) {
  if (i >= n) onsa__panic(ONSA__MSG("index out of range"), file, line);
  return i;
}

/* ---- integer helpers (spec §3.4) ------------------------------------------
 * ONSA__INT_TYPES is the one table of the integer types; every helper below is
 * instantiated from it. For a type T (name N, unsigned image UT, bit width
 * BITS, limits MIN / MAX, SIGNED 1 or 0, MAXP1 = MAX + 1 as a double):
 *   onsa__add_N / sub / mul / div / rem / neg / abs / shl / shr   checked (panic)
 *   onsa__wadd_N / wsub / wmul                                    wrapping
 *   onsa__sadd_N / ssub / smul                                    saturating
 *   onsa__min_N / max                                             plain
 *   onsa__cadd_N / csub / cmul / cdiv                             checked, bool + out
 *   onsa__div_euclid_N / rem_euclid                               checked
 *   onsa__trunc_N_F / onsa__trunc_sat_N_F                          float to integer
 *
 * No helper has undefined behaviour for any operands (R-10), and no helper
 * compares a value with a limit its type always meets (`-Wtype-limits`,
 * R-67): what depends on the sign is written once for each sign
 * (ONSA__INT_SIGNED_1 / _0). The checks of `+ - *` are the compiler's overflow
 * builtins, which compute the exact result (R-10); a check is a comparison
 * and a branch to `onsa__panic`, which under `panic = "trap"` / `"reset"` is
 * the trap or the reset hook and nothing else. Without the builtins
 * (ONSA__HAS_BUILTIN_OVERFLOW 0) the checks compute in a type that holds every
 * result (types of 32 bits or fewer) or test the operands before the
 * operation (64 bits). Wrapping arithmetic is done in unsigned types no
 * narrower than `unsigned int`, so the promotion of a narrow type to `int`
 * never overflows; a conversion back to a signed T keeps the low bits (two's
 * complement, which every compiler Onsa supports does). */
#define ONSA__INT_TYPES(X)                                                                                 \
  X(i8, int8_t, uint8_t, 8, INT8_MIN, INT8_MAX, 1, 128.0)                                                 \
  X(i16, int16_t, uint16_t, 16, INT16_MIN, INT16_MAX, 1, 32768.0)                                         \
  X(i32, int32_t, uint32_t, 32, INT32_MIN, INT32_MAX, 1, 2147483648.0)                                    \
  X(i64, int64_t, uint64_t, 64, INT64_MIN, INT64_MAX, 1, 9223372036854775808.0)                           \
  X(u8, uint8_t, uint8_t, 8, 0, UINT8_MAX, 0, 256.0)                                                      \
  X(u16, uint16_t, uint16_t, 16, 0, UINT16_MAX, 0, 65536.0)                                               \
  X(u32, uint32_t, uint32_t, 32, 0, UINT32_MAX, 0, 4294967296.0)                                          \
  X(u64, uint64_t, uint64_t, 64, 0, UINT64_MAX, 0, 18446744073709551616.0)

#ifndef ONSA__HAS_BUILTIN_OVERFLOW
#if defined(__has_builtin)
#if __has_builtin(__builtin_add_overflow) && __has_builtin(__builtin_sub_overflow) && __has_builtin(__builtin_mul_overflow)
#define ONSA__HAS_BUILTIN_OVERFLOW 1
#endif
#elif defined(__GNUC__) && __GNUC__ >= 5
#define ONSA__HAS_BUILTIN_OVERFLOW 1
#endif
#ifndef ONSA__HAS_BUILTIN_OVERFLOW
#define ONSA__HAS_BUILTIN_OVERFLOW 0
#endif
#endif

#if ONSA__HAS_BUILTIN_OVERFLOW
#define ONSA__INT_CHECKED(N, T, UT, BITS, MIN, MAX, SIGNED, MAXP1)                                         \
  ONSA__INLINE bool onsa__cadd_##N(T a, T b, T* r) { return !__builtin_add_overflow(a, b, r); }             \
  ONSA__INLINE bool onsa__csub_##N(T a, T b, T* r) { return !__builtin_sub_overflow(a, b, r); }             \
  ONSA__INLINE bool onsa__cmul_##N(T a, T b, T* r) { return !__builtin_mul_overflow(a, b, r); }
#else
#define ONSA__INT_CHECKED(N, T, UT, BITS, MIN, MAX, SIGNED, MAXP1) ONSA__INT_CHECKED_##BITS(N, T, UT, MIN, MAX, SIGNED)
/* 32 bits or fewer: the exact result in a 64-bit type (int64_t for a signed
 * T, uint64_t for an unsigned one, where a difference below 0 wraps above MAX). */
#define ONSA__WIDE_1 int64_t
#define ONSA__WIDE_0 uint64_t
#define ONSA__IN_RANGE_1(w, WIDE, MIN, MAX) ((w) >= (WIDE)(MIN) && (w) <= (WIDE)(MAX))
#define ONSA__IN_RANGE_0(w, WIDE, MIN, MAX) ((w) <= (WIDE)(MAX))
#define ONSA__INT_CHECKED_WIDE(N, T, MIN, MAX, SIGNED, WIDE)                                               \
  ONSA__INLINE bool onsa__cadd_##N(T a, T b, T* r) {                                                        \
    WIDE w = (WIDE)a + (WIDE)b;                                                                           \
    if (!ONSA__IN_RANGE_##SIGNED(w, WIDE, MIN, MAX)) return false;                                         \
    *r = (T)w;                                                                                            \
    return true;                                                                                          \
  }                                                                                                       \
  ONSA__INLINE bool onsa__csub_##N(T a, T b, T* r) {                                                        \
    WIDE w = (WIDE)a - (WIDE)b;                                                                           \
    if (!ONSA__IN_RANGE_##SIGNED(w, WIDE, MIN, MAX)) return false;                                         \
    *r = (T)w;                                                                                            \
    return true;                                                                                          \
  }                                                                                                       \
  ONSA__INLINE bool onsa__cmul_##N(T a, T b, T* r) {                                                        \
    WIDE w = (WIDE)a * (WIDE)b;                                                                           \
    if (!ONSA__IN_RANGE_##SIGNED(w, WIDE, MIN, MAX)) return false;                                         \
    *r = (T)w;                                                                                            \
    return true;                                                                                          \
  }
#define ONSA__INT_CHECKED_8(N, T, UT, MIN, MAX, SIGNED) ONSA__INT_CHECKED_WIDE(N, T, MIN, MAX, SIGNED, ONSA__WIDE_##SIGNED)
#define ONSA__INT_CHECKED_16 ONSA__INT_CHECKED_8
#define ONSA__INT_CHECKED_32 ONSA__INT_CHECKED_8
/* 64 bits: the operands are tested before the operation; the product is
 * formed in UT, then checked by dividing back (exact unless it wrapped). */
#define ONSA__INT_CHECKED_64(N, T, UT, MIN, MAX, SIGNED) ONSA__INT_CHECKED_64_##SIGNED(N, T, UT, MIN, MAX)
#define ONSA__INT_CHECKED_64_1(N, T, UT, MIN, MAX)                                                         \
  ONSA__INLINE bool onsa__cadd_##N(T a, T b, T* r) {                                                        \
    if ((b > 0 && a > (T)((MAX) - b)) || (b < 0 && a < (T)((MIN) - b))) return false;                     \
    *r = (T)((UT)a + (UT)b);                                                                              \
    return true;                                                                                          \
  }                                                                                                       \
  ONSA__INLINE bool onsa__csub_##N(T a, T b, T* r) {                                                        \
    if ((b < 0 && a > (T)((MAX) + b)) || (b > 0 && a < (T)((MIN) + b))) return false;                     \
    *r = (T)((UT)a - (UT)b);                                                                              \
    return true;                                                                                          \
  }                                                                                                       \
  ONSA__INLINE bool onsa__cmul_##N(T a, T b, T* r) {                                                        \
    T p;                                                                                                  \
    if (a == 0 || b == 0) {                                                                               \
      *r = 0;                                                                                             \
      return true;                                                                                        \
    }                                                                                                     \
    if ((a == (T)-1 && b == (MIN)) || (b == (T)-1 && a == (MIN))) return false;                           \
    p = (T)((UT)a * (UT)b);                                                                               \
    if (p / b != a) return false;                                                                         \
    *r = p;                                                                                               \
    return true;                                                                                          \
  }
#define ONSA__INT_CHECKED_64_0(N, T, UT, MIN, MAX)                                                         \
  ONSA__INLINE bool onsa__cadd_##N(T a, T b, T* r) {                                                        \
    if (a > (T)((MAX) - b)) return false;                                                                 \
    *r = (T)(a + b);                                                                                      \
    return true;                                                                                          \
  }                                                                                                       \
  ONSA__INLINE bool onsa__csub_##N(T a, T b, T* r) {                                                        \
    if (a < b) return false;                                                                              \
    *r = (T)(a - b);                                                                                      \
    return true;                                                                                          \
  }                                                                                                       \
  ONSA__INLINE bool onsa__cmul_##N(T a, T b, T* r) {                                                        \
    T p;                                                                                                  \
    if (a == 0 || b == 0) {                                                                               \
      *r = 0;                                                                                             \
      return true;                                                                                        \
    }                                                                                                     \
    p = (T)(a * b);                                                                                       \
    if (p / b != a) return false;                                                                         \
    *r = p;                                                                                               \
    return true;                                                                                          \
  }
#endif

/* What every integer type has, whatever its sign. */
#define ONSA__INT_OPS(N, T, UT, BITS, MIN, MAX, SIGNED, MAXP1)                                             \
  ONSA__INLINE T onsa__add_##N(T a, T b, const char* f, uint32_t l) {                                       \
    T r;                                                                                                  \
    if (!onsa__cadd_##N(a, b, &r)) onsa__panic(ONSA__MSG("integer overflow in `+`"), f, l);                  \
    return r;                                                                                             \
  }                                                                                                       \
  ONSA__INLINE T onsa__sub_##N(T a, T b, const char* f, uint32_t l) {                                       \
    T r;                                                                                                  \
    if (!onsa__csub_##N(a, b, &r)) onsa__panic(ONSA__MSG("integer overflow in `-`"), f, l);                  \
    return r;                                                                                             \
  }                                                                                                       \
  ONSA__INLINE T onsa__mul_##N(T a, T b, const char* f, uint32_t l) {                                       \
    T r;                                                                                                  \
    if (!onsa__cmul_##N(a, b, &r)) onsa__panic(ONSA__MSG("integer overflow in `*`"), f, l);                  \
    return r;                                                                                             \
  }                                                                                                       \
  ONSA__INLINE T onsa__div_##N(T a, T b, const char* f, uint32_t l) {                                       \
    T r;                                                                                                  \
    if (b == 0) onsa__panic(ONSA__MSG("division by zero"), f, l);                                           \
    if (!onsa__cdiv_##N(a, b, &r)) onsa__panic(ONSA__MSG("integer overflow in `/`"), f, l);                  \
    return r;                                                                                             \
  }                                                                                                       \
  ONSA__INLINE T onsa__shl_##N(T a, uint32_t n, const char* f, uint32_t l) {                                \
    if (n >= (BITS)) onsa__panic(ONSA__MSG("shift amount exceeds the bit width"), f, l);                    \
    return (T)(UT)(1u * (UT)a << n);                                                                      \
  }                                                                                                       \
  ONSA__INLINE T onsa__wadd_##N(T a, T b) { return (T)(UT)(1u * (UT)a + (UT)b); }                           \
  ONSA__INLINE T onsa__wsub_##N(T a, T b) { return (T)(UT)(1u * (UT)a - (UT)b); }                           \
  ONSA__INLINE T onsa__wmul_##N(T a, T b) { return (T)(UT)(1u * (UT)a * (UT)b); }                           \
  ONSA__INLINE T onsa__min_##N(T a, T b) { return a < b ? a : b; }                                          \
  ONSA__INLINE T onsa__max_##N(T a, T b) { return a > b ? a : b; }

/* The division of each sign, which onsa__div_N uses. */
#define ONSA__INT_DIV(N, T, UT, BITS, MIN, MAX, SIGNED, MAXP1) ONSA__INT_DIV_##SIGNED(N, T, MIN)
#define ONSA__INT_DIV_1(N, T, MIN)                                                                         \
  ONSA__INLINE bool onsa__cdiv_##N(T a, T b, T* r) {                                                        \
    if (b == 0) return false;                                                                             \
    if (a == (MIN) && b == (T)-1) return false;                                                           \
    *r = (T)(a / b);                                                                                      \
    return true;                                                                                          \
  }                                                                                                       \
  /* `MIN % -1` is 0 (spec §3.4, R-19): every remainder by -1 is, and C's     \
   * `MIN % -1` is undefined, so -1 never reaches `%`. */                                                 \
  ONSA__INLINE T onsa__rem_##N(T a, T b, const char* f, uint32_t l) {                                       \
    if (b == 0) onsa__panic(ONSA__MSG("division by zero"), f, l);                                           \
    if (b == (T)-1) return 0;                                                                             \
    return (T)(a % b);                                                                                    \
  }
#define ONSA__INT_DIV_0(N, T, MIN)                                                                         \
  ONSA__INLINE bool onsa__cdiv_##N(T a, T b, T* r) {                                                        \
    if (b == 0) return false;                                                                             \
    *r = (T)(a / b);                                                                                      \
    return true;                                                                                          \
  }                                                                                                       \
  ONSA__INLINE T onsa__rem_##N(T a, T b, const char* f, uint32_t l) {                                       \
    if (b == 0) onsa__panic(ONSA__MSG("division by zero"), f, l);                                           \
    return (T)(a % b);                                                                                    \
  }

#define ONSA__INT_SIGNED(N, T, UT, BITS, MIN, MAX, SIGNED, MAXP1) ONSA__INT_SIGNED_##SIGNED(N, T, UT, MIN, MAX)

/* A signed type. */
#define ONSA__INT_SIGNED_1(N, T, UT, MIN, MAX)                                                             \
  ONSA__INLINE T onsa__neg_##N(T a, const char* f, uint32_t l) {                                            \
    if (a == (MIN)) onsa__panic(ONSA__MSG("integer overflow in negation"), f, l);                           \
    return (T)(0u - (UT)a);                                                                               \
  }                                                                                                       \
  ONSA__INLINE T onsa__abs_##N(T a, const char* f, uint32_t l) {                                            \
    if (a == (MIN)) onsa__panic(ONSA__MSG("integer overflow in `abs`"), f, l);                              \
    return a < 0 ? (T)(0u - (UT)a) : a;                                                                   \
  }                                                                                                       \
  /* Arithmetic for a negative `a` (spec §3.4): -1 - ((-1 - a) >> n), where   \
   * -1 - a is in [0, MAX], so nothing overflows or shifts a negative value,  \
   * and a narrow T promoted to int stays arithmetic. */                                                  \
  ONSA__INLINE T onsa__shr_##N(T a, uint32_t n, const char* f, uint32_t l) {                                \
    if (n >= 8u * sizeof(T)) onsa__panic(ONSA__MSG("shift amount exceeds the bit width"), f, l);            \
    if (a < 0) return (T)((T)-1 - (T)((T)((T)-1 - a) >> n));                                              \
    return (T)((UT)a >> n);                                                                               \
  }                                                                                                       \
  ONSA__INLINE T onsa__sadd_##N(T a, T b) {                                                                 \
    T r;                                                                                                  \
    if (onsa__cadd_##N(a, b, &r)) return r;                                                                \
    return b < 0 ? (MIN) : (MAX);                                                                         \
  }                                                                                                       \
  ONSA__INLINE T onsa__ssub_##N(T a, T b) {                                                                 \
    T r;                                                                                                  \
    if (onsa__csub_##N(a, b, &r)) return r;                                                                \
    return b > 0 ? (MIN) : (MAX);                                                                         \
  }                                                                                                       \
  ONSA__INLINE T onsa__smul_##N(T a, T b) {                                                                 \
    T r;                                                                                                  \
    if (onsa__cmul_##N(a, b, &r)) return r;                                                                \
    return (a < 0) != (b < 0) ? (MIN) : (MAX);                                                            \
  }                                                                                                       \
  ONSA__INLINE T onsa__div_euclid_##N(T a, T b, const char* f, uint32_t l) {                                \
    T q = onsa__div_##N(a, b, f, l);                                                                       \
    T r = (T)(a % b);                                                                                     \
    if (r < 0) q = (b > 0) ? onsa__sub_##N(q, (T)1, f, l) : onsa__add_##N(q, (T)1, f, l);                   \
    return q;                                                                                             \
  }                                                                                                       \
  ONSA__INLINE T onsa__rem_euclid_##N(T a, T b, const char* f, uint32_t l) {                                \
    T r = onsa__rem_##N(a, b, f, l);                                                                       \
    if (r < 0) r = (b < 0) ? (T)(r - b) : (T)(r + b);                                                     \
    return r;                                                                                             \
  }

/* An unsigned type: nothing is below 0. */
#define ONSA__INT_SIGNED_0(N, T, UT, MIN, MAX)                                                             \
  ONSA__INLINE T onsa__neg_##N(T a, const char* f, uint32_t l) {                                            \
    if (a != 0) onsa__panic(ONSA__MSG("negation of an unsigned value"), f, l);                              \
    return a;                                                                                             \
  }                                                                                                       \
  ONSA__INLINE T onsa__abs_##N(T a, const char* f, uint32_t l) {                                            \
    (void)f;                                                                                              \
    (void)l;                                                                                              \
    return a;                                                                                             \
  }                                                                                                       \
  ONSA__INLINE T onsa__shr_##N(T a, uint32_t n, const char* f, uint32_t l) {                                \
    if (n >= 8u * sizeof(T)) onsa__panic(ONSA__MSG("shift amount exceeds the bit width"), f, l);            \
    return (T)(a >> n);                                                                                   \
  }                                                                                                       \
  ONSA__INLINE T onsa__sadd_##N(T a, T b) {                                                                 \
    T r;                                                                                                  \
    if (onsa__cadd_##N(a, b, &r)) return r;                                                                \
    return (MAX);                                                                                         \
  }                                                                                                       \
  ONSA__INLINE T onsa__ssub_##N(T a, T b) {                                                                 \
    T r;                                                                                                  \
    if (onsa__csub_##N(a, b, &r)) return r;                                                                \
    return (MIN);                                                                                         \
  }                                                                                                       \
  ONSA__INLINE T onsa__smul_##N(T a, T b) {                                                                 \
    T r;                                                                                                  \
    if (onsa__cmul_##N(a, b, &r)) return r;                                                                \
    return (MAX);                                                                                         \
  }                                                                                                       \
  ONSA__INLINE T onsa__div_euclid_##N(T a, T b, const char* f, uint32_t l) { return onsa__div_##N(a, b, f, l); } \
  ONSA__INLINE T onsa__rem_euclid_##N(T a, T b, const char* f, uint32_t l) { return onsa__rem_##N(a, b, f, l); }

/* `I32.trunc(x)` panics out of range or on NaN; `I32.trunc_sat(x)`
 * saturates and maps NaN to 0 (spec §3.3, §3.4). Only cast values whose
 * integral part fits (C11 6.3.1.4). MAXP1 is exact in either format, unlike
 * MAX in general (R-19); saturation returns the integer constant MAX (R-10). */
#define ONSA__TRUNC(N, T, MIN, MAX, MAXP1, F, FT, WT, VALUE, LOW_BAD)                                     \
  ONSA__INLINE T onsa__trunc_##N##_##F(FT v, const char* f, uint32_t l) {                                 \
    WT x;                                                                                                 \
    if (isnan(v)) onsa__panic(ONSA__MSG("conversion of NaN to an integer"), f, l);                        \
    x = VALUE;                                                                                            \
    if ((LOW_BAD) || x >= (WT)(MAXP1))                                                                    \
      onsa__panic(ONSA__MSG("float out of range for the integer type"), f, l);                            \
    return (T)x;                                                                                          \
  }                                                                                                       \
  ONSA__INLINE T onsa__trunc_sat_##N##_##F(FT v) {                                                        \
    WT x;                                                                                                 \
    if (isnan(v)) return 0;                                                                               \
    x = VALUE;                                                                                            \
    if (x <= (WT)(MIN)) return (MIN);                                                                     \
    if (x >= (WT)(MAXP1)) return (MAX);                                                                   \
    return (T)x;                                                                                          \
  }

/* In float the open interval (MIN - 1, MAXP1) includes e.g. -0.9 for
 * unsigned types (S-189). For i32, MIN - 1 rounds to MIN and the next
 * float below MIN is already out of range, so test x < MIN instead. */
#define ONSA__TRUNC_F32_8(N, T, MIN, MAX, MAXP1, SIGNED)                                                  \
  ONSA__TRUNC(N, T, MIN, MAX, MAXP1, f32, float, float, v, x <= (float)(MIN) - 1.0f)
#define ONSA__TRUNC_F32_16 ONSA__TRUNC_F32_8
#define ONSA__TRUNC_F32_32(N, T, MIN, MAX, MAXP1, SIGNED)                                                 \
  ONSA__TRUNC(N, T, MIN, MAX, MAXP1, f32, float, float, v, SIGNED ? x < (float)(MIN) : x <= -1.0f)

/* For double inputs or 64-bit results compare after truncation in double. */
#define ONSA__TRUNC_WIDE(N, T, MIN, MAX, MAXP1, F, FT)                                                    \
  ONSA__TRUNC(N, T, MIN, MAX, MAXP1, F, FT, double, trunc((double)v), x < (double)(MIN))
#define ONSA__TRUNC_F32_64(N, T, MIN, MAX, MAXP1, SIGNED) ONSA__TRUNC_WIDE(N, T, MIN, MAX, MAXP1, f32, float)
#define ONSA__INT_TRUNC(N, T, UT, BITS, MIN, MAX, SIGNED, MAXP1)                                          \
  ONSA__TRUNC_F32_##BITS(N, T, MIN, MAX, MAXP1, SIGNED)                                                   \
  ONSA__TRUNC_WIDE(N, T, MIN, MAX, MAXP1, f64, double)

ONSA__INT_TYPES(ONSA__INT_CHECKED)
ONSA__INT_TYPES(ONSA__INT_DIV)
ONSA__INT_TYPES(ONSA__INT_OPS)
ONSA__INT_TYPES(ONSA__INT_SIGNED)
ONSA__INT_TYPES(ONSA__INT_TRUNC)

/* `<to>.narrow(x)` (spec §3.3): onsa__narrow_<from>_<to>(x, &r) is true and
 * stores the value when it is in the range of the target type. The generated
 * file instantiates the pairs it uses with ONSA__DEFINE_NARROW(from, its C
 * type, its sign, to, its C type, its sign). The test of each pair of signs
 * compares no value with a limit its type always meets, and no signed value
 * with an unsigned one (R-11, R-145): a value of the same sign is in range
 * when it converts back to itself; a signed one also needs to be 0 or more;
 * an unsigned one to a signed type needs to be below 2^(bits of the target - 1). */
#define ONSA__NARROW_TEST_11(FT, TT, x) ((FT)(TT)(x) == (x))
#define ONSA__NARROW_TEST_00(FT, TT, x) ((FT)(TT)(x) == (x))
#define ONSA__NARROW_TEST_10(FT, TT, x) ((x) >= 0 && (FT)(TT)(x) == (x))
#define ONSA__NARROW_TEST_01(FT, TT, x) (((uint64_t)(x) >> (8u * sizeof(TT) - 1u)) == 0u)
#define ONSA__NARROW_TEST(FS, TS) ONSA__NARROW_TEST_##FS##TS
#define ONSA__DEFINE_NARROW(F, FT, FS, T, TT, TS)                                                          \
  ONSA__INLINE bool onsa__narrow_##F##_##T(FT x, TT* r) {                                                   \
    if (!ONSA__NARROW_TEST(FS, TS)(FT, TT, x)) return false;                                               \
    *r = (TT)x;                                                                                           \
    return true;                                                                                          \
  }

/* ---- float helpers (spec §3.3, §13.4, S-25) ------------------------------ */
ONSA__INLINE float onsa__fmin_f32(float a, float b) {
  if (isnan(a) || isnan(b)) return NAN;
  if (a == 0.0f && b == 0.0f) return (signbit(a) || signbit(b)) ? -0.0f : 0.0f;
  return a < b ? a : b;
}
ONSA__INLINE float onsa__fmax_f32(float a, float b) {
  if (isnan(a) || isnan(b)) return NAN;
  if (a == 0.0f && b == 0.0f) return (signbit(a) && signbit(b)) ? -0.0f : 0.0f;
  return a > b ? a : b;
}
ONSA__INLINE double onsa__fmin_f64(double a, double b) {
  if (isnan(a) || isnan(b)) return NAN;
  if (a == 0.0 && b == 0.0) return (signbit(a) || signbit(b)) ? -0.0 : 0.0;
  return a < b ? a : b;
}
ONSA__INLINE double onsa__fmax_f64(double a, double b) {
  if (isnan(a) || isnan(b)) return NAN;
  if (a == 0.0 && b == 0.0) return (signbit(a) && signbit(b)) ? -0.0 : 0.0;
  return a > b ? a : b;
}
/* Round half to even. The generated code never changes the rounding mode,
 * so rint under the default FE_TONEAREST is exactly this. */
ONSA__INLINE float onsa__round_f32(float x) { return rintf(x); }
ONSA__INLINE double onsa__round_f64(double x) { return rint(x); }
/* `to_bits()` of a NaN is the positive quiet NaN (spec §3.4, S-106); the
 * values are the Core's, written above by the C backend. */
ONSA__INLINE uint32_t onsa__bits_f32(float x) {
  uint32_t b;
  if (isnan(x)) return ONSA__NAN_BITS_F32;
  memcpy(&b, &x, 4);
  return b;
}
/* §15.5: from_bits and fmod can produce subnormals even with FTZ set.
 * Keep just the sign when the exponent is zero. */
ONSA__INLINE float onsa__from_bits_f32(uint32_t b) {
#ifdef ONSA__FP_FTZ
  union { uint32_t w; float f; } x;
  if (!(b & UINT32_C(0x7f800000))) b &= UINT32_C(0x80000000);
  x.w = b;
  return x.f;
#else
  float x;
  memcpy(&x, &b, 4);
  return x;
#endif
}
ONSA__INLINE uint64_t onsa__bits_f64(double x) {
  uint64_t b;
  if (isnan(x)) return ONSA__NAN_BITS_F64;
  memcpy(&b, &x, 8);
  return b;
}
ONSA__INLINE double onsa__from_bits_f64(uint64_t b) {
#ifdef ONSA__FP_FTZ
  union { uint64_t w; double f; } x;
  if (!(b & UINT64_C(0x7ff0000000000000))) b &= UINT64_C(0x8000000000000000);
  x.w = b;
  return x.f;
#else
  double x;
  memcpy(&x, &b, 8);
  return x;
#endif
}
ONSA__INLINE float onsa__fmod_f32(float a, float b) {
#ifdef ONSA__FP_FTZ
  union { float f; uint32_t w; } x = { fmodf(a, b) };
  return onsa__from_bits_f32(x.w);
#else
  return fmodf(a, b);
#endif
}
ONSA__INLINE double onsa__fmod_f64(double a, double b) {
#ifdef ONSA__FP_FTZ
  union { double f; uint64_t w; } x = { fmod(a, b) };
  return onsa__from_bits_f64(x.w);
#else
  return fmod(a, b);
#endif
}

/* ---- software double on ARM with a single-precision FPU (spec §15.5) ---- */
#ifdef ONSA__FP_FTZ
#if defined(__arm__) && defined(__ARM_FP) && !(__ARM_FP & 8)
#define ONSA__F64_SOFT 1
#endif

/* Raw bits: no floating-point operation (even a test for NaN). */
ONSA__INLINE uint64_t onsa__raw_f64(double a) {
  union { double v; uint64_t b; } x = { a };
  return x.b;
}
ONSA__INLINE double onsa__soft_flush(double a) {
  return onsa__from_bits_f64(onsa__raw_f64(a));
}

#define ONSA__F64_SIGN (UINT64_C(1) << 63)
#define ONSA__F64_MIN (UINT64_C(1) << 52)
ONSA__INLINE uint64_t onsa__mag_f64(double a) {
  return onsa__raw_f64(a) & ~ONSA__F64_SIGN;
}
ONSA__INLINE double onsa__zero_f64(double a) {
  return onsa__from_bits_f64(onsa__raw_f64(a) & ONSA__F64_SIGN);
}
ONSA__INLINE float onsa__soft_d2f(double a) {
  /* Test before rounding. The biased exponent of FLT_MIN in F64 is 1023 - 126. */
  return (float)(onsa__mag_f64(a) < 897 * ONSA__F64_MIN ? onsa__zero_f64(a) : a);
}

/* Only a product or quotient rounded to +/-MIN can hide a tiny result.
 * Sums and differences this small are exact multiples of 2^-1074.
 * Both helpers assume normal inputs: Onsa makes no subnormal value, and a
 * subnormal input is one of the values exempt from agreement (§15.5). */
static ONSA__NOINLINE ONSA__UNUSED double onsa__mul_min(double r, double a, double b) {
  /* The product of the 53-bit significands is within 2^52 of 2^104 or
   * 2^105. Both boundaries have 64 low zero bits, so bit 63 of the low
   * product is the sign of the difference from the boundary. */
  uint64_t x = ONSA__F64_MIN | (onsa__raw_f64(a) & (ONSA__F64_MIN - 1));
  uint64_t v = ONSA__F64_MIN | (onsa__raw_f64(b) & (ONSA__F64_MIN - 1));
  return (x * v & ONSA__F64_SIGN) ? onsa__zero_f64(r) : r;
}
static ONSA__NOINLINE ONSA__UNUSED double onsa__div_min(double r, double a, double b) {
  /* |a| * 2^1022 < |b|, by adding 1022 to the exponent of the normal input. */
  return onsa__mag_f64(a) + 1022 * ONSA__F64_MIN < onsa__mag_f64(b) ? onsa__zero_f64(r) : r;
}
ONSA__INLINE double onsa__soft_mul(double a, double b) {
  double r = a * b;
  return onsa__mag_f64(r) == ONSA__F64_MIN ? onsa__mul_min(r, a, b) : onsa__soft_flush(r);
}
ONSA__INLINE double onsa__soft_div(double a, double b) {
  double r = a / b;
  return onsa__mag_f64(r) == ONSA__F64_MIN ? onsa__div_min(r, a, b) : onsa__soft_flush(r);
}
ONSA__INLINE double onsa__soft_add(double a, double b) {
  return onsa__soft_flush(a + b);
}
ONSA__INLINE double onsa__soft_sub(double a, double b) {
  return onsa__soft_flush(a - b);
}
#endif

/* The emitter supplies whole operands, each evaluated once. Span addition
 * uses the same selector, including in strict mode. */
#ifdef ONSA__F64_SOFT
#define ONSA__F64_ADD onsa__soft_add
#define ONSA__F64_SUB onsa__soft_sub
#define ONSA__F64_MUL onsa__soft_mul
#define ONSA__F64_DIV onsa__soft_div
#define ONSA__D2F onsa__soft_d2f
#else
#define ONSA__F64_ADD(a, b) (a + b)
#define ONSA__F64_SUB(a, b) (a - b)
#define ONSA__F64_MUL(a, b) (a * b)
#define ONSA__F64_DIV(a, b) (a / b)
#define ONSA__D2F(a) ((float)a)
#endif

/* ---- spans (spec §5.3, S-12) ----------------------------------------------
 * ONSA__DEFINE_SPAN(N, T) defines onsa__span_N { T* ptr; uint32_t len; } and
 * the sequence helpers over it. The generated file instantiates the element
 * types it uses. */
#define ONSA__DEFINE_SPAN(N, T)                                                                            \
  typedef struct onsa__span_##N {                                                                          \
    T* ptr;                                                                                               \
    uint32_t len;                                                                                         \
  } onsa__span_##N;                                                                                        \
  ONSA__INLINE onsa__span_##N onsa__span_##N##_of(T* ptr, uint32_t len) {                                    \
    onsa__span_##N s;                                                                                      \
    s.ptr = ptr;                                                                                          \
    s.len = len;                                                                                          \
    return s;                                                                                             \
  }                                                                                                       \
  ONSA__INLINE onsa__span_##N onsa__slice_##N(onsa__span_##N s, uint32_t from, uint32_t to, const char* f,    \
                                           uint32_t l) {                                                  \
    if (from > to || to > s.len) onsa__panic(ONSA__MSG("slice out of range"), f, l);                        \
    return onsa__span_##N##_of(s.ptr + from, to - from);                                                   \
  }                                                                                                       \
  ONSA__INLINE void onsa__fill_##N(onsa__span_##N s, T v) {                                                  \
    uint32_t i;                                                                                           \
    for (i = 0; i < s.len; i++) s.ptr[i] = v;                                                             \
  }                                                                                                       \
  ONSA__INLINE void onsa__copy_from_##N(onsa__span_##N d, onsa__span_##N s, const char* f, uint32_t l) {      \
    if (d.len != s.len) onsa__panic(ONSA__MSG("span lengths differ"), f, l);                                \
    if (d.len) memmove(d.ptr, s.ptr, (size_t)d.len * sizeof(T));                                          \
  }

#define ONSA__DEFINE_SPAN_ADD_F32(N)                                                                       \
  ONSA__INLINE void onsa__add_from_##N(onsa__span_##N d, onsa__span_##N s, const char* f, uint32_t l) {       \
    uint32_t i;                                                                                           \
    if (d.len != s.len) onsa__panic(ONSA__MSG("span lengths differ"), f, l);                                \
    for (i = 0; i < d.len; i++) d.ptr[i] = (float)(d.ptr[i] + s.ptr[i]);                                  \
  }
#define ONSA__DEFINE_SPAN_ADD_F64(N)                                                                       \
  ONSA__INLINE void onsa__add_from_##N(onsa__span_##N d, onsa__span_##N s, const char* f, uint32_t l) {       \
    uint32_t i;                                                                                           \
    if (d.len != s.len) onsa__panic(ONSA__MSG("span lengths differ"), f, l);                                \
    for (i = 0; i < d.len; i++) d.ptr[i] = ONSA__F64_ADD(d.ptr[i], s.ptr[i]);                             \
  }
#define ONSA__DEFINE_SPAN_ADD_INT(N, IN)                                                                   \
  ONSA__INLINE void onsa__add_from_##N(onsa__span_##N d, onsa__span_##N s, const char* f, uint32_t l) {       \
    uint32_t i;                                                                                           \
    if (d.len != s.len) onsa__panic(ONSA__MSG("span lengths differ"), f, l);                                \
    for (i = 0; i < d.len; i++) d.ptr[i] = onsa__add_##IN(d.ptr[i], s.ptr[i], f, l);                       \
  }

#endif /* ONSA__RUNTIME_H */
