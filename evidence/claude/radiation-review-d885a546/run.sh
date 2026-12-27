#!/bin/bash
# Claude: own isolated replay of the eleven candidate modules. Stops at the first failure.
set -euo pipefail
export PATH=/home/claude/lean/lean-4.35.0-linux/bin:$PATH LC_ALL=C LEAN_NUM_THREADS=2
R=/home/claude/cl242-host; W=/home/claude/rad; O=$W/out; rm -rf /home/claude/rad/out; mkdir -p $O; cd $R
[ -z "$(git status --porcelain)" ]
P=$(lake env printenv LEAN_PATH); export LEAN_PATH=$O:$P
M=(PacketCorrelation FundedRead FundedTail FundedPhase FundedDecoder FundedWindow FundedFlux ProtectedClock AxisCurrent CurrentTransport RadiationBridge)
for m in "${M[@]}"; do s=$(date +%s); lean -DwarningAsError=true -R $W/src -o $O/$m.olean -i $O/$m.ilean $W/src/$m.lean > $O/$m.log 2>&1; echo "$m build 0 $(( $(date +%s)-s ))s $(wc -c < $O/$m.log)B"; done
for m in "${M[@]}"; do leanchecker $m > $O/$m.kernel 2>&1; echo "$m kernel 0"; done
{ echo "import Lean"; for m in "${M[@]}"; do echo "import $m"; done; cat <<LEAN
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let new : Array Name := #[$(printf '\`%s,' "${M[@]}" | sed 's/,$//')]
  let mut out : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let md := env.header.moduleNames[idx.toNat]!
      if new.contains md then
        let ax ← Lean.collectAxioms n
        let ok := if ax.all (fun a => a == \`propext || a == \`Quot.sound) then "ok" else "BAD"
        out := out.push s!"{ok}\t{md}\t{n}\t{if ci matches .thmInfo _ then "theorem" else "other"}\t{if n.isInternalDetail then "internal" else "public"}\t{ax.toList}"
  for l in out.qsort (· < ·) do IO.println l
LEAN
} > $W/All.lean
lean -DmaxRecDepth=20000 $W/All.lean > $O/all.tsv 2>&1; echo "audit 0"
