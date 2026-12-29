#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
modules=(C1NativeGap C1FiniteTests C1Omega C1RealModulus C1Polar C1Shift C1Global)
lib="$out/.lake/build/lib/lean"
mkdir -p "$lib"
IFS=: read -r -a dirs <<<"${LEAN_PATH:?use the built CNNA comparison environment}"
for dir in "${dirs[@]}"; do
    [[ -d "$dir" ]] || continue
    for dep in "$dir"/*; do
        [[ -e "$dep" ]] || continue
        name=$(basename "$dep")
        [[ "$name" != C1* && ! -e "$lib/$name" ]] || continue
        ln -s "$(realpath "$dep")" "$lib/$name"
    done
done
for m in "${modules[@]}"; do
    cp "$m.lean" "$out/"
done
cd "$out"
printf 'leanprover/lean4:v4.35.0\n' > lean-toolchain
cat >lakefile.toml <<'TOML'
name = "C1Proof"
defaultTargets = ["C1Proof"]

[leanOptions]
warningAsError = true

[[lean_lib]]
name = "C1Proof"
roots = ["C1NativeGap", "C1FiniteTests", "C1Omega", "C1RealModulus", "C1Polar", "C1Shift", "C1Global"]
TOML
export LEAN_NUM_THREADS=1
lake --version
for m in "${modules[@]}"; do
    sha256sum "$m.lean"
    lake build "+$m:olean"
done
lake build
echo "isolated lake build exit=0"
