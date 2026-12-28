#!/bin/bash
# Claude host run for request 30e5c3f0 (CL-322, CL-323). Stops at the first failure. No supplied script is executed.
set -uo pipefail
export PATH=/home/claude/lean/lean-4.35.0-linux/bin:$PATH LC_ALL=C.UTF-8 LEAN_NUM_THREADS=1; R=/home/claude/cl242-host; W=/home/claude/host322; O=$W/out; cd $R
STOCK=$(lake env printenv LEAN_PATH); A=$W/o322; B=$W/o323; rm -rf /home/claude/host322/o322 /home/claude/host322/o323; mkdir $A $B; : > $O/exits.txt; : > $O/commands.txt
run(){ local want=$1 l=$2; shift 2; printf '%q ' "$@" >> $O/commands.txt; echo >> $O/commands.txt; local rc=0; "$@" > $O/$l 2>&1 || rc=$?; echo "$l exit=$rc expected=$want $(date -u +%T)" >> $O/exits.txt; [ $rc -eq $want ] || { echo "STOP at $l"; exit 1; }; }
[ "$(git rev-parse HEAD)" = 2335de8c5b82a947dcf4c0d0bf5c4ceab879088a ] && [ -z "$(git status --porcelain)" ] || { echo "STOP worktree"; exit 1; }
I=$R/knowledge/reports/OPTIONAL_CHOICE_FREE_IO_CL322; M=$R/knowledge/reports/OPTIONAL_NATIVE_RING_CL323; mkdir -p $O/build $O/kernel $O/negative
export LEAN_PATH=$A:$STOCK
for m in BinaryDigits NativeDecimal BinaryOrder DriverArguments BinaryPort DecimalSpec BinaryRun BinaryTrace BinaryGain Demo Gain; do run 0 build/$m.log lean -j1 -DwarningAsError=true -o $A/$m.olean $I/$m.lean; done
for m in BinaryDigits NativeDecimal BinaryOrder DriverArguments BinaryPort DecimalSpec BinaryRun BinaryTrace BinaryGain Demo Gain; do run 0 kernel/$m.log leanchecker --verbose $m; done
C9=BinaryDigits,NativeDecimal,BinaryOrder,DriverArguments,BinaryPort,DecimalSpec,BinaryRun,BinaryTrace,BinaryGain
python3 -I $W/audit.py $C9 BinaryGain,DecimalSpec > $O/Audit322Common.lean; python3 -I $W/audit.py Demo Demo > $O/Audit322Demo.lean; python3 -I $W/audit.py Gain Gain > $O/Audit322Gain.lean
for x in Common Demo Gain; do run 0 audit322_$x.tsv lean -DwarningAsError=true $O/Audit322$x.lean; done
for m in DecimalSpec Demo DriverArguments Gain NativeDecimal; do run 0 endpoints_$m.log lean -DwarningAsError=true candidates/CL-322/24e544d01ad64d81ac904e1f00ac1d20/Endpoints-$m.lean.txt; done
run 0 runtime.log python3 -I $W/runtime.py
export LEAN_PATH=$B:$STOCK
for m in NativeRingMacro RingExamples RingStress; do run 0 build/$m.log lean -j1 -DwarningAsError=true -o $B/$m.olean $M/$m.lean; done
for m in NativeRingMacro RingExamples RingStress; do run 0 kernel/$m.log leanchecker --verbose $m; done
python3 -I $W/audit.py NativeRingMacro,RingExamples,RingStress,Phase3_0212.NativeRingCertificate RingExamples,RingStress > $O/Audit323.lean; run 0 audit323.tsv lean -DwarningAsError=true $O/Audit323.lean
T=candidates/CL-323/579b74784d3e46f28b3b123cf1c7d870
run 0 endpoints_ring.log lean -DwarningAsError=true $T/Endpoints.lean.txt
run 0 proof_structure.log lean -DwarningAsError=true $T/ProofStructure.lean.txt
for x in FalseFast FalsePlain FalseWide NonPolynomial; do run 1 negative/$x.log lean -DwarningAsError=true $T/tests/$x.lean.txt; done
run 0 negative/ExplicitFalse.log lean -DwarningAsError=true $T/tests/ExplicitFalse.lean.txt
[ -z "$(git status --porcelain)" ] || { echo "STOP worktree changed"; exit 1; }
echo "ALL STEPS OK $(date -u +%T)"
