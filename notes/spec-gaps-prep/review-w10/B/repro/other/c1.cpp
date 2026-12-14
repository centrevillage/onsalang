#include <string>
struct S { std::string s; };
extern "C" int f(S s) { return (int)s.s.size(); }
