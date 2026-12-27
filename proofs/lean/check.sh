#!/bin/sh
# Rechecks every proof here. Needs Lean 4.27.0 (`lean` on PATH, or in $LEAN); no other package.
#   check.sh              check the committed files
#   check.sh BLOOD        first export the code again with this compiler and require the same bytes,
#                         so that the proofs are about the source in this checkout
set -eu
here=$(cd "$(dirname "$0")" && pwd)
lean=${LEAN:-lean}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp "$here"/*.lean "$out"
if [ $# -gt 0 ]; then
    (cd "$here/../.." && "$1" proof --lean std.hash.crc32) > "$out/fresh"
    cmp "$out/fresh" "$here/Crc32Code.lean" || { echo "the exported code changed: replace Crc32Code.lean and check again"; exit 1; }
fi
cd "$out"
ulimit -s unlimited 2>/dev/null || true
for m in Bir Crc32Spec Crc32Code Sym Crc32Math Crc32Tables Crc32Proof Crc32Short Crc32; do
    LEAN_PATH="$out" "$lean" -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" || { cat "$m.log"; echo "FAILED: $m"; exit 1; }
done
cat Crc32.log
if grep -vq "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" Crc32.log; then echo "FAILED: an unexpected axiom"; exit 1; fi
echo "ok: every proof checks"
