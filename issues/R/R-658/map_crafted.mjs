// prints one onsa_web request (cmd map) to feed b/helper's bin `web` (one request per line)
// node map_crafted.mjs dag 24        -> 20 KB, 24 s in a dev build (x2 per level)
// node map_crafted.mjs chain 2000    -> 5 MB, peak 1.9 GB (names kept per level)
const [kind, D] = [process.argv[2], Number(process.argv[3])];
const body = f => ({flow:f, inputs:[], counter:'None', fast:0, bulk:0, tokens:[], rows:[]});
const child = (k, name) => ({name, kind:{Node:[{Child:k},[]]}, key:'Output', path:[], text:null, shape:null, ty:'S', bulk:false, offset:0, size:0, bulk_offset:null, below:null});
const bodies = [];
for (let i = 0; i < D; i++) { const b = body('x'+i); b.rows = kind === 'dag' ? [child(i+1,'a'), child(i+1,'b')] : [child(i+1,'n'.repeat(1000))]; bodies.push(b); }
bodies.push(body('x'+D));
const p = {id:'b', bodies};
console.log(JSON.stringify({cmd:'map', old:p, new:p}));
