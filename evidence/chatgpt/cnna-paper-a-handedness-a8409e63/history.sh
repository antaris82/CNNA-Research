#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "${1:-$here/source}" && pwd)"
prefix="$(cd "$root" && lean --print-prefix)"
export PATH="$prefix/bin:$PATH"
tmp="$(mktemp -d)"
cd "$tmp"
cp -r "$here"/historical/. .
cp -rs "$root/.lake/build/lib/lean/LocalStar/." LocalStar/
export LEAN_PATH="$tmp:$root/.lake/build/lib/lean:$prefix/lib/lean"
for m in Quad RealFromResponse Relabel Check OmegaUnique LocalStar.SelectionControls Rev2Probe; do
  f=$(echo "$m" | tr '.' '/')
  echo "Source $f.lean"
  lean -DwarningAsError=true -o "$f.olean" "$f.lean"
  leanchecker --verbose "$m"
  echo "PASS $m"
done
