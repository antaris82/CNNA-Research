# Dot · independent host verification

Review both manuscripts and identify the received evidence commit, PDF hashes and exact source revision in the response. A positive replay of the unmodified graph and a judgment on mathematical scope are separate results. Please keep any change to a paper or production code outside this review record.

## Requested run

Use an external working directory and a clean source checkout. The paths in this example are local variables. Run the evidence scripts from the received folder, separate from the checkout.

~~~sh
set -eu
evidence=$PWD
work=$(mktemp -d)
base=529867eb90b86d138fa521cac4fa9cb3beb2542d
git -C /path/to/CNNA-Research worktree add --detach "$work/base" "$base"
cd "$work/base"
git status --porcelain
lean --version
lake --version
python3 knowledge/review.py rebuild
python3 "$evidence/check.py" "$work/base" "$work/checks"
python3 "$evidence/verify.py" "$work/base"
python3 "$evidence/host.py" "$work/base" "$work/clean"
~~~

The last command checks all input digests before compiling the transitive graph serially into a fresh directory. It uses the original imports and original proofs, including all 59 candidate dependencies and targets in the open candidate graph. It invokes leanchecker and the two declaration probes for each cited module. Compilation failures block only their descendants. Keep status.tsv and failed logs even if the script exits nonzero. Inspect the new catalogue files against the frozen tables, allowing for line terminators only after an explicit comparison. The full project gate and the separate Mathlib project are outside this script.

For the focused native Lake test, run the following in the baseline checkout with its declared Lean version. Preserve the actual exit codes.

~~~sh
LEAN_NUM_THREADS=1 lake build +Phase3_0214.CL111Comparison +Phase3_0139.DiagonalReadout +Phase3_0163.GenesisMassTransport +Phase3_0212.CL114Ritz +Phase3_0212.CL114Filter
~~~

First priority is an original-path run of those targets. Compare c111_ensemble_mismatch and its full type with the alternate algebraic proof. Check the original ChannelStep route before treating GF5 as replayed in the production graph. The original integration records are in checks/receipts.tsv.

## Diagnostic reproductions

Only after retaining the unmodified results, the following commands reproduce the local variants. They require the compiled prerequisite objects from the preceding graph. They create no checkout files.

~~~sh
export LEAN_PATH="$work/clean/objects:$(lean --print-prefix)/lib/lean"
python3 "$evidence/slice2.py" "$work/base" "$work/gf2"
python3 "$evidence/slice5.py" "$work/base" "$work/gf5"
LEAN_PATH="$work/gf2:$LEAN_PATH" python3 "$evidence/probes.py" "$work/check2" Phase3_0214.CL111Comparison
LEAN_PATH="$work/gf5:$LEAN_PATH" python3 "$evidence/probes.py" "$work/check5" Phase3_0163.GenesisMassTransport Phase3_0212.CL114Ritz Phase3_0212.CL114Filter
~~~

Report the ordinary and diagnostic paths separately. Include environment, exit codes, first failed dependency, axiom discrepancies, unexpected imports, and the affected R or B numbers. For scientific counterchecks, reconstruct the two pulse states and verify the full pairing, compare fixed and varying worlds in R §§11–13, then check the signs of both one-step powers and the threshold quantifiers in B §§9–14. A response can use the format in [REVIEW.md](REVIEW.md).
