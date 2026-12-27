#!/bin/sh
# Compares the Lean model with real compiled Blood: about 1,600 results and traps.
#   run.sh BLOOD
# Puts two files in std/ while it runs and removes them again.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
blood=$1
lean=${LEAN:-lean}
leanc=${LEANC:-$(dirname "$(command -v "$lean")")/leanc}
out=$(mktemp -d)
trap 'rm -rf "$out"; rm -f "$root/std/zz_ops.blood" "$root/std/zz_ops_tests.blood"' EXIT
cp "$here/ops.blood.txt" "$root/std/zz_ops.blood"
cp "$here/../Bir.lean" "$here/../Crc32Code.lean" "$here/Gen.lean" "$out"
cd "$root"
"$blood" proof --lean $(sed -n 's/^pub fn \([a-z]*\)(.*/std.zzops.\1/p' "$here/ops.blood.txt") > "$out/Ops.lean"
cd "$out"
for m in Bir Crc32Code Ops Gen; do LEAN_PATH="$out" "$lean" -o "$m.olean" -c "$m.c" "$m.lean"; done
"$leanc" -O1 -o gen Bir.c Crc32Code.c Ops.c Gen.c
(ulimit -s unlimited; ./gen "$root/std/zz_ops_tests.blood")
cd "$root"
"$blood" test std/zz_ops_tests.blood
