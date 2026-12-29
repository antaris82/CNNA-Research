#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "${1:-$here/source}" && pwd)"
tmp="$(mktemp -d)"
echo "Replay directory $tmp"
cd "$root"
sha256sum --quiet -c "$here/audit/sources.sha256"
compiler="$(lean --print-prefix)"
export PATH="$compiler/bin:$PATH"
lean --version | grep -F 'version 4.35.0'
unset LEAN_PATH
mapfile -t targets < <(sed 's/^/+/;s/$/:olean/' "$here/audit/lake-targets.txt")
lake build "${targets[@]}" > "$tmp/build.log" 2>&1 || { tail -30 "$tmp/build.log"; exit 1; }
tail -1 "$tmp/build.log"
export CNNA_LIB="$root/.lake/build/lib/lean"
cd "$tmp"
mkdir proof audit
cp "$here"/proof/*.lean proof/
cp "$here"/audit/*.lean "$here"/audit/modules.txt audit/
cp "$here"/*.py "$here"/modules.sh "$here"/numeric.sh .
export LEAN_PATH="$tmp/proof:$CNNA_LIB:$compiler/lib/lean"
python3 kernel.py > kernel-replay.log
(cd proof && bash ../modules.sh ../audit)
lean -DwarningAsError=true audit/NativeProbe.lean >audit/native.log
lean -DwarningAsError=true audit/SupplementProbe.lean >audit/supplement.log
lean -DwarningAsError=true audit/NewAxioms.lean >audit/NewAxioms.log
python3 "$here/verify.py" "$tmp/audit"
bash numeric.sh
