#!/bin/bash
# Claude host run for host request 5893f197 (CL-324 R2, Phase3_0271). Usage: run_271.sh COMMIT. Stops at the first failure.
# Own runner adapted from run_270.sh; nothing supplied with the request is executed. Targeted variant after the deliberate resource stop of the
# full canonical prerequisite build: no prereq_rest build, no scoped export, no DeclMeta (they need the whole canonical import closure).
set -euo pipefail
export PATH=/home/claude/lean/lean-4.35.0-linux/bin:$PATH LC_ALL=C
S=$1; R=/home/claude/host271/wt; W=/home/claude/host271; O=$W/out
cd $R; [ -z "$(git status --porcelain)" ]; [ "$(git rev-parse HEAD)" = "$S" ]
mapfile -t NEW < <(grep -v '^$' $W/new.txt); mapfile -t OLD < <(grep -v '^$' $W/retained.txt)
A=(); for m in "${NEW[@]}" "${OLD[@]}"; do A+=(--module "$m"); done
run(){ local l=$1; shift; printf '%q ' "$@" | sed 's/ $//' >> $O/commands.txt; echo >> $O/commands.txt; local rc=0; "$@" > $O/$l 2>&1 || rc=$?; echo "exit=$rc" >> $O/$l; echo "$l $rc $(date -u +%T)" >> $O/exits.txt; [ $rc -eq 0 ]; }
[ ! -e "$O/scoped" ]
run prepare.log python3 -E -s -B tools/export/prepare_scoped.py --out $O/scoped "${A[@]}"
run targeted_build.log lake --wfail --fail-fast --no-ansi build "${NEW[@]}"
run kernel.log lake env leanchecker -v "${NEW[@]}"
{ echo "import Lean"; for m in "${NEW[@]}"; do echo "import $m"; done
cat <<LEAN
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut out : Array String := #[]
  let new : Array Name := #[$(printf '\\`%s,' "${NEW[@]}" | sed 's/\\//g; s/,$//')]
  for (n, ci) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let md := env.header.moduleNames[idx.toNat]!
      if new.contains md then
        let ax ← Lean.collectAxioms n
        let k := if ci matches .thmInfo _ then "theorem" else "other"
        let i := if n.isInternalDetail then "internal" else "public"
        let ok := if ax.all (fun a => a == \`propext || a == \`Quot.sound) then "ok" else "BAD"
        out := out.push s!"{ok}\t{md}\t{n}\t{k}\t{i}\t{ax.toList}"
  for l in out.qsort (· < ·) do IO.println l
LEAN
} > $O/AllConstants.lean
run all_constants.log lake env lean -DwarningAsError=true -DmaxRecDepth=20000 $O/AllConstants.lean
{ for m in "${NEW[@]}"; do echo "import $m"; done; echo; awk -F'\t' '$4=="theorem" && $5=="public" && $3 !~ /^_private/ {print "#print axioms " $3}' $O/all_constants.log; } > $O/EndpointProbe.lean
run endpoint_probe.log lake env lean -DwarningAsError=true -Dformat.width=100000 $O/EndpointProbe.lean
[ -z "$(git status --porcelain)" ]; echo "TARGETED 5893f197 OK $(date -u +%T)"
