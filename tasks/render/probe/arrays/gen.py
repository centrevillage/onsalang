import sys
# forms of a line of N elements in the state; one test each, 480 or fewer samples by process of one render
forms={
'struct_push':'''struct Ring {{ buf: [F32; {N}], w: U32 }}
impl Default for Ring {{ rt fn default() -> Ring {{ Ring {{ buf: [0.0; {N}], w: 0 }} }} }}
rt fn push(r: Ring, x: F32) -> Ring {{
  var n = r
  n.buf[n.w] = x
  n.w = if n.w + 1 == {N} {{ 0 }} else {{ n.w + 1 }}
  n
}}
rt fn get(r: Ring, d: U32) -> F32 {{ r.buf[(r.w + {N} - 1 - d) % {N}] }}
flow f(x: F32 at sample) -> F32 at sample {{
  let old = prev~(^r)
  let y = get(old, 3)
  let r = push(old, x)
  y
}}
''',
'if_push':'''struct Ring {{ buf: [F32; {N}], w: U32 }}
impl Default for Ring {{ rt fn default() -> Ring {{ Ring {{ buf: [0.0; {N}], w: 0 }} }} }}
rt fn push(r: Ring, x: F32) -> Ring {{
  var n = r
  n.buf[n.w] = x
  n.w = if n.w + 1 == {N} {{ 0 }} else {{ n.w + 1 }}
  n
}}
rt fn get(r: Ring, d: U32) -> F32 {{ r.buf[(r.w + {N} - 1 - d) % {N}] }}
flow f(x: F32 at sample) -> F32 at sample {{
  let old = prev~(^r)
  let y = get(old, 3)
  let r = if x > 0.0 {{ push(old, x) }} else {{ old }}
  y
}}
''',
'write_first':'''struct Ring {{ buf: [F32; {N}], w: U32 }}
impl Default for Ring {{ rt fn default() -> Ring {{ Ring {{ buf: [0.0; {N}], w: 0 }} }} }}
rt fn push(r: Ring, x: F32) -> Ring {{
  var n = r
  n.buf[n.w] = x
  n.w = if n.w + 1 == {N} {{ 0 }} else {{ n.w + 1 }}
  n
}}
rt fn get(r: Ring, d: U32) -> F32 {{ r.buf[(r.w + {N} - 1 - d) % {N}] }}
flow f(x: F32 at sample) -> F32 at sample {{
  let old = prev~(^r)
  let r = push(old, x)
  let y = get(old, 3)
  y
}}
''',
'builtin_delay':'''flow f(x: F32 at sample) -> F32 at sample {{ delay~(x, {N}) }}
''',
'builtin_vdelay':'''flow f(x: F32 at sample) -> F32 at sample {{ vdelay~(x, 3.0, {N}) }}
''',
'stereo_any':'''rt fn put(old: [[F32; 2]; {N}], i: U32, x: F32) -> [[F32; 2]; {N}] {{
  var n = old
  n[i] = [x, x]
  n
}}
flow f(x: F32 at sample) -> F32 at sample {{
  let w: U32 = (prev~(^w) + 1) % {N}
  let old: [[F32; 2]; {N}] = prev~(^r)
  let y = old[w][1]
  let r: [[F32; 2]; {N}] = put(old, w, x)
  y
}}
''',
'none':'''flow f(x: F32 at sample) -> F32 at sample {{
  let w: U32 = (prev~(^w) + 1) % {N}
  let y = prev~(x) + F32.from(w % 2)
  y
}}
''',
}
form,N,frames=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
print(forms[form].format(N=N))
print(f'''test "t" {{
  let x = [0.5; {frames}]
  let o = f.render(x, 48000.0)
  assert(o.out[0] < 100.0)
}}''')
