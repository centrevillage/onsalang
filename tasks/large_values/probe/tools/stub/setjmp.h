#pragma once
typedef long long jmp_buf[20];int setjmp(jmp_buf) __attribute__((returns_twice));void longjmp(jmp_buf,int) __attribute__((noreturn));
