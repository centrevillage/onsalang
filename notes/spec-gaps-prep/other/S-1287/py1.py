def env(gate, attack, release): return (attack, release)
def env_kw(gate, /, *, attack, release): return (attack, release)
print("pos", env(1.0, 0.01, 0.1))
print("kw reorder", env(1.0, release=0.1, attack=0.01))
print("kwonly", env_kw(1.0, release=0.1, attack=0.01))
for src in ["env_kw(1.0, 0.01, 0.1)", "env_kw(gate=1.0, attack=0.01, release=0.1)", "env(1.0, attack=0.01, attack=0.2)"]:
    try: print(src, eval(src))
    except Exception as e: print(src, type(e).__name__, e)
f = env_kw
print("value call keeps names", f(1.0, attack=0.01, release=0.1))
import inspect; print(inspect.signature(env_kw))
