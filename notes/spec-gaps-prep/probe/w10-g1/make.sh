#!/bin/bash
# Builds the probe trees of w10/g1-package-tree.md on a local ext4 (FIFO and
# non-UTF-8 names cannot be made on the shared folder). Usage: make.sh DIR
set -u
B=${1:-/tmp/g1}
rm -rf "$B"; mkdir -p "$B"; cd "$B"
man() { mkdir -p "$1"; printf '[package]\nname = "x"\nedition = "2026"\n' > "$1/onsa.toml"; }
ok() { mkdir -p "$(dirname "$1")"; printf 'pub fn f() -> I32 { 1 }\n' > "$1"; }
# S-633: names that are not UTF-8
man t633a; ok t633a/m.onsa; ok t633a/$'\xff.onsa'
man t633b; ok t633b/m.onsa; printf 'x' > t633b/$'\xff.txt'
man t633c; ok t633c/m.onsa; mkdir t633c/$'\xffdir'; ok t633c/$'\xffdir'/a.onsa
man t633d; ok t633d/m.onsa; mkdir t633d/$'\xffempty'
man t633e; ok t633e/m.onsa; mkdir -p t633e/$'\xffdir2'; printf 'x' > t633e/$'\xffdir2'/r.md
man t633f; ok t633f/m.onsa; ok t633f/$'caf\xe9.onsa'
man t633g; ok t633g/m.onsa; ok t633g/tests/$'\xff.onsa'
man t633h; ok t633h/m.onsa; ok t633h/.$'\xff'.onsa
man t633i; ok t633i/m.onsa; ok t633i/'café.onsa'
# S-634: onsa.toml that is a broken link, a directory, a FIFO
man t634a; ok t634a/m.onsa; ok t634a/sub/b.onsa; ln -s nowhere.toml t634a/sub/onsa.toml
man t634b; ok t634b/m.onsa; ok t634b/sub/b.onsa; mkdir t634b/sub/onsa.toml
man t634c; ok t634c/m.onsa; ok t634c/sub/b.onsa; mkfifo t634c/sub/onsa.toml
mkdir -p t634d/inner; ok t634d/inner/a.onsa; ln -s nowhere.toml t634d/onsa.toml
mkdir -p t634e/inner; ok t634e/inner/a.onsa; mkdir t634e/onsa.toml
mkdir -p t634f/inner; ok t634f/inner/a.onsa; mkfifo t634f/onsa.toml
man t634g; mkdir -p t634g/mid; ok t634g/mid/a.onsa; ln -s nowhere.toml t634g/mid/onsa.toml
# S-635: a passed .onsa that is a FIFO / socket
man t635a; ok t635a/m.onsa; mkfifo t635a/p.onsa
mkdir -p t635b; mkfifo t635b/p.onsa
man t635c; ok t635c/m.onsa; python3 -c "import socket,sys; s=socket.socket(socket.AF_UNIX); s.bind(sys.argv[1])" t635c/s.onsa
# S-637: a passed link whose name is not .onsa
man t637/base; ok t637/base/sub/b.onsa; ok t637/base/m.onsa; ln -s base/sub/b.onsa t637/cut; ln -s base/onsa.toml t637/foo
ln -s base/sub/b.onsa t637/cut.onsa
mkdir -p t637/loose; ok t637/loose/q.onsa; ln -s loose/q.onsa t637/lq
# S-638: names in other cases
man t638; ok t638/m.onsa; ok t638/Tests/a.onsa; ok t638/TARGET/b.onsa; ok t638/c.ONSA; man t638/Nest; mv t638/Nest/onsa.toml t638/Nest/ONSA.TOML; ok t638/Nest/d.onsa
# S-646: tests/ that cannot be read (root: chmod has no effect); a non-UTF-8 and a link in tests/
man t646a; ok t646a/m.onsa; mkdir t646a/tests; printf '\xff\xfe' > t646a/tests/bad.onsa
man t646b; ok t646b/m.onsa; mkdir t646b/tests; ln -s nowhere t646b/tests/l.onsa
man t646c; ok t646c/m.onsa; mkdir t646c/tests; mkfifo t646c/tests/f.onsa
man t646d; ok t646d/m.onsa; mkdir t646d/tests; ok t646d/tests/a.onsa
# S-636/S-645/S-657/S-658: narrowed check
man t647a; printf 'use nope.{g}\npub fn f() -> I32 { 1 }\n' > t647a/alpha.onsa; ok t647a/sub/beta.onsa
printf 'pub flow voice(x: F32 at sample) -> F32 at sample { x }\n' >> t647a/sub/beta.onsa
man t647b; ok t647b/Bad-Dir/a.onsa; ok t647b/Bad-Dir/b.onsa
man t647c; printf 'use b.{g}\npub fn f() -> I32 { 1 }\n' > t647c/a.onsa; printf 'use a.{f}\npub fn g() -> I32 { 1 }\n' > t647c/b.onsa
man t647d; ok t647d/std/a.onsa; ok t647d/std/z.onsa
man t647e; printf 'pub fn f() -> I32 { 1 }\npub fn f() -> I32 { 2 }\n' > t647e/a.onsa; ok t647e/b.onsa
man t658; printf 'pub flow voice(x: F32 at sample) -> F32 at sample { x }\npub flow only_in_alpha(x: F32 at sample) -> F32 at sample { x }\n' > t658/alpha.onsa
mkdir -p t658/sub; printf 'use alpha.{only_in_alpha}\npub fn h() -> I32 { 1 }\npub flow beta(x: F32 at sample) -> F32 at sample { x }\n' > t658/sub/beta.onsa
mkdir -p t658/dsp; printf 'pub flow voice(x: F32 at sample) -> F32 at sample { x }\n' > t658/dsp/b.onsa
# S-835: unknown key and bad UTF-8
mkdir -p t835a; printf '[package]\nname = "x"\nedition = "2026"\nbogus = 1\n' > t835a/onsa.toml; printf '\xff\xfe' > t835a/m.onsa
mkdir -p t835b; printf '[package]\nname = "x"\nedition = "2026"\nbogus = 1\n' > t835b/onsa.toml; printf 'fn (' > t835b/m.onsa
mkdir -p t835c; printf '[package]\nname = "x"\nedition = "2026"\nbogus = 1\n' > t835c/onsa.toml; ok t835c/m.onsa; ln -s nowhere t835c/l.onsa
# more (added after the first run)
man t633j; ok t633j/m.onsa; man t633j/$'\xffnest'; ok t633j/$'\xffnest'/a.onsa
man t633k/$'\xffroot'; ok t633k/$'\xffroot'/m.onsa
mkdir -p lone/$'\xffd'; ok lone/$'\xffd'/ok.onsa; ok lone/$'\xfe.onsa'
man t638b; ok t638b/nest/d.onsa; printf '[package]\nname = "y"\nedition = "2026"\n' > t638b/nest/ONSA.TOML
man t657b; printf 'pub fn na(s: Str) -> U32 {\n  s.len()\n}\n' > t657b/alpha.onsa; mkdir -p t657b/sub; printf 'pub fn h() -> I32 { 1 }\npub flow beta(x: F32 at sample) -> F32 at sample { x }\n' > t657b/sub/beta.onsa
# permissions (run the binary as nobody: chmod 000 has no effect for root), see perm.sh
echo built "$B"
