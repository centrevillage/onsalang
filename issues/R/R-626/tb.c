#include <stdio.h>
#include <stdlib.h>
struct A { int f; };
struct B { int f; };
__attribute__((noinline))
int foo (struct B *b1, void *p, int c, int v)
{
  struct B *b = (struct B *)p;
  struct A *a = (struct A *)p;
  b1->f = 1;
  b->f = v;
  int k;
  if (c) k = 0; else k = c;
  a[k].f = v;
  b->f = v;
  return b1->f;
}
int main (void)
{
  void *p = malloc (sizeof (struct A));
  int res = foo ((struct B *)p, p, 0, 42);
  printf("%d (want 42)\n", res);
  return 0;
}
