#pragma once
/* 測り用の代わり: panic は trap になる。process の入口の手間は入らない */
typedef int jmp_buf[1];
#define setjmp(x) 0
#define longjmp(x, y) __builtin_trap()
