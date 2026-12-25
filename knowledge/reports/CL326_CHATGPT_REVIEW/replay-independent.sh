#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/../cnna" && pwd)
C="$ROOT/candidates/CL-326/19992b8dac1d454eb3aedd570052d17a"
T=$(cd "$(dirname "$0")" && pwd)
export PATH="$ROOT/../toolchain/lean-4.35.0-linux/bin:$PATH"
export LEAN_PATH="$T/olean:$ROOT/.lake/build/lib/lean"
cd "$T/flat"
while IFS=$'\t' read -r m f kind; do
  echo "BEGIN $m"
  lean -j1 -DwarningAsError=true -o "$T/olean/$m.olean" "$m.lean"
  echo "PASS $m"
done < "$C/build-order.tsv" > "$T/build.log" 2>&1
# Reproduce the original 30-module kernel replay in one environment.
leanchecker --verbose $(cut -f1 "$C/build-order.tsv") > "$T/kernel.log" 2>&1
cp "$C/AxiomAudit.lean.txt" "$T/AxiomAudit.lean"
cp "$C/DependencyAudit.lean.txt" "$T/DependencyAudit.lean"
cp "$C/Endpoints.lean.txt" "$T/Endpoints.lean"
cd "$T"
lean -j1 -DwarningAsError=true AxiomAudit.lean > axioms_all.tsv
lean -j1 -DwarningAsError=true DependencyAudit.lean > dependencies.log
lean -j1 -DwarningAsError=true Endpoints.lean > axioms.log
cmp "$T/axioms_all.tsv" "$C/axioms_all.tsv"
cmp "$T/dependencies.log" "$C/dependencies.log"
cmp "$T/axioms.log" "$C/axioms.log"
python3 -B "$C/controls.py" > "$T/dot-controls-replay.log"
cmp "$T/dot-controls-replay.log" "$C/controls.log"
echo CL326_INDEPENDENT_REPLAY_PASS
