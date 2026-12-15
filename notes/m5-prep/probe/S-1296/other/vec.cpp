// S-1296: std::vector<T>(n) value-initializes each element.
#include <cstdint>
#include <cstdio>
#include <vector>

enum class Mode : uint8_t { Off, Low, High };
enum class Odd : uint8_t { A = 1, B = 2 };   // no enumerator with the value 0
struct Mix { float gain; bool on; int32_t n; };                 // no user-provided constructor
struct Dflt { float gain = 1.0f; bool on = true; };            // default member initializers
struct Ctor { Mode m; Ctor() : m(Mode::High) {} };              // a user-provided default constructor
using Fn = uint32_t (*)(uint32_t);

int main() {
  std::vector<float> f(2);
  std::vector<bool> b(2);
  std::vector<char32_t> c(2);
  std::vector<Mode> m(2);
  std::vector<Odd> o(2);
  std::vector<Mix> x(2);
  std::vector<Dflt> d(2);
  std::vector<Ctor> k(2);
  std::vector<Fn> p(2);
  std::printf("float %g, bool %d, char32_t %u\n", f[1], (int)b[1], (unsigned)c[1]);
  std::printf("Mode %u (Off), Odd %u (no enumerator)\n", (unsigned)m[1], (unsigned)o[1]);
  std::printf("Mix { %g, %d, %d }\n", x[1].gain, (int)x[1].on, x[1].n);
  std::printf("Dflt { %g, %d } (member initializers)\n", d[1].gain, (int)d[1].on);
  std::printf("Ctor.m %u (High, the constructor)\n", (unsigned)k[1].m);
  std::printf("Fn null %d\n", p[1] == nullptr);
  return 0;
}
