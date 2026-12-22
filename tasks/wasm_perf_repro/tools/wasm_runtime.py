"""生成 C を .wasm にするとき用に、実行時のヘッダを直して写す。補助の関数はいつも展開し、生成した関数は ALLINL=1 のときだけ展開する。
   python3 wasm_runtime.py <生成 C の場所> <出力先>"""
import glob, os, shutil, sys
src, out = sys.argv[1:3]
os.makedirs(out, exist_ok=True)
for f in glob.glob(src + "/*.[ch]"): shutil.copy(f, out)
s = open(out + "/onsa__runtime.h").read()
k = "#define ONSA__INLINE static inline ONSA__UNUSED"
assert s.count(k) == 1, "ONSA__INLINE の定義が変わった"
s = s.replace(k, "#define ONSA__INLINE static __attribute__((always_inline)) inline ONSA__UNUSED")
i = s.rstrip().rfind("#endif")
s = s[:i] + """#undef ONSA__INLINE
#if ALLINL
#define ONSA__INLINE static __attribute__((always_inline)) inline ONSA__UNUSED
#else
#define ONSA__INLINE static inline ONSA__UNUSED
#endif
""" + s[i:]
open(out + "/onsa__runtime.h", "w").write(s)
