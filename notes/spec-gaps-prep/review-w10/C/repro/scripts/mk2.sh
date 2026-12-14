#!/bin/bash
# extra trees for S-647 (advisor C). Usage: mk2.sh DIR
set -u
B=$1; rm -rf "$B"; mkdir -p "$B"; cd "$B"
man() { mkdir -p "$1"; printf '[package]\nname = "x"\nedition = "2026"\n' > "$1/onsa.toml"; }
ok() { mkdir -p "$(dirname "$1")"; printf 'pub fn f() -> I32 { 1 }\n' > "$1"; }
# u1: item `b` of a.onsa and the child module a/b.onsa (E0304, position at the item)
man u1; printf 'pub fn b() -> I32 { 1 }\n' > u1/a.onsa; ok u1/a/b.onsa
# u2: item `b` of a.onsa and the file-less child module a/b/ (E0304, note at the first file under a/b/)
man u2; printf 'pub fn b() -> I32 { 1 }\n' > u2/a.onsa; ok u2/a/b/c.onsa; ok u2/a/b/d.onsa
# u3: nested bad directories
man u3; ok u3/Bad-Dir/a.onsa; ok u3/Bad-Dir/sub/c.onsa; ok u3/Bad-Dir/Worse-Dir/d.onsa; ok u3/Bad-Dir/Worse-Dir/e.onsa
# u5: an error of a dependency hides an error of the passed file
man u5; printf 'pub fn f(x: Nope) -> I32 { 1 }\n' > u5/a.onsa; printf 'use a.{f}\npub fn g() -> I32 { f(true, 2) }\n' > u5/b.onsa; ok u5/c.onsa
# u5b: u5 with a.onsa fixed
man u5b; printf 'pub fn f(x: I32) -> I32 { 1 }\n' > u5b/a.onsa; printf 'use a.{f}\npub fn g() -> I32 { f(true, 2) }\n' > u5b/b.onsa; ok u5b/c.onsa
# u6: a cycle of three, and an unrelated file
man u6; printf 'use b.{g}\npub fn f() -> I32 { 1 }\n' > u6/a.onsa; printf 'use c.{h}\npub fn g() -> I32 { 1 }\n' > u6/b.onsa; printf 'use a.{f}\npub fn h() -> I32 { 1 }\n' > u6/c.onsa; ok u6/d.onsa
printf 'use a.{f}\npub fn k() -> I32 { f() }\n' > u6/e.onsa
# u7: the edit of b.onsa breaks a caller in a.onsa (not a grouped diagnostic)
man u7; printf 'use b.{g}\npub fn f() -> I32 { g() }\n' > u7/a.onsa; printf 'pub fn g(x: I32) -> I32 { x }\n' > u7/b.onsa
# u8: a lowering E0200 of the passed file, hidden by a check error of an unrelated file (S-1337)
man u8; printf 'pub fn na(s: Str) -> U32 {\n  s.len()\n}\n' > u8/alpha.onsa; printf 'pub fn z() -> I32 { true }\n' > u8/other.onsa
# u9: the passed file has its own diagnostic and is under a bad directory whose first file is another
man u9; ok u9/Bad-Dir/a.onsa; printf 'pub fn z() -> I32 { true }\n' > u9/Bad-Dir/b.onsa
echo built $B
