exec(open("/tmp/advw9/e939/run.py").read().split("g=[")[0])
g=["struct","error","size","panic","internal"]
run("big_unused", "pub struct Big { a: [[U8; 65536]; 65536] }\npub struct Other { a: U32 }\n", grep=g)
run("big_used", "pub struct Big { a: [[U8; 65536]; 65536] }\npub struct Other { a: U32 }\npub fn f(b: Big) -> U8 { 0 }\n", grep=g)
run("big_generic_unused", "pub struct W[T] { a: [[T; 65536]; 65536] }\npub struct Use { w: W[U8] }\n", grep=g)
