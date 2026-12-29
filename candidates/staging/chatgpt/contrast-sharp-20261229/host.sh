#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source_tree=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
test -z "$(ls -A "$out")"
exec > >(tee "$out/host.log") 2>&1
cd "$here"
sha256sum --check SHA256SUMS
cd "$source_tree"
test "$(git rev-parse HEAD)" = "d78726ea42cc091791aaee126b2063b10414bc37"
test -z "$(git status --porcelain --untracked-files=no)"
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.35.0'
export LEAN_NUM_THREADS=1
lake env lean --version
read -r -a targets <<< "$(python3 "$here/replay.py" --targets)"
test "${#targets[@]}" -ge 1
lake build "${targets[@]}"
lake env python3 "$here/replay.py" "$out"
diff -u "$here/expected.tsv" "$out/native.tsv"
(
    echo 'import SharpTrial'
    awk -F '\t' 'NR>1 {print "#check " $4}' "$here/expected.tsv"
) > "$out/Names.lean"
lake env bash -c 'cd "$1"; export LEAN_PATH="$1:$LEAN_PATH"; lean -j1 -DElab.async=false -DwarningAsError=true Names.lean' _ "$out" > "$out/names.log"
test "$(grep -c '^replaying ' "$out/kernel.log")" = 9
test "$(wc -l < "$out/axioms.log")" = 37
cd "$out"
sha256sum kernel.log native.tsv axioms.log names.log > RESULT.sha256
echo 'PASS sharpness supplement only'
