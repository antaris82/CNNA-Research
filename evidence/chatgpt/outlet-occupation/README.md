# Outlet occupation review

Read [Occupation.md](Occupation.md) for the argument and its physical limits. No source PDFs are included.

## Reproduction

Use Lean 4.35.0 and Python 3 with assertions enabled in a clean directory. Build the native repository dependencies on LEAN_PATH, including Phase3_0212.CR19b74WordParity and Phase3_0244.CL205GCount. Place the files from this folder alongside the following exact source files, in this order.

1. From evidence/chatgpt at 347e2ee5408bf79af409f2a2ccca1fa925b083e6 take powered-detectors/Powered.lean, single-source/Source.lean and joint-occupations/Joint.lean.
2. Add [PairCheck.lean](https://github.com/antaris82/CNNA-Research/blob/146822e563107b18e287d538e5641248d7d1c710/evidence/claude/joint-occupations-review/PairCheck.lean), then skew-records/Wave.lean from the same ChatGPT revision.
3. Add [RegisterCheck.lean](https://github.com/antaris82/CNNA-Research/blob/9aa381f1d6e5c530554fbe7f61669922afd8a32a/evidence/claude/skew-records-review/RegisterCheck.lean), then register-histories/Traces.lean from the same ChatGPT revision.
4. Add [LayerCheck.lean](https://github.com/antaris82/CNNA-Research/blob/33cff50c6aaa468546a4663359d45bf234df707f/evidence/claude/register-histories-review/LayerCheck.lean) and [CountCheck.lean](https://github.com/antaris82/CNNA-Research/blob/24ef03c83c32c18f1b1e469c67d33bd44aff4a49/evidence/claude/count-literature/CountCheck.lean). All four Check modules are Claude's work.

Run in the flat directory with no older evidence modules on the search path.

```bash
set -eu
export LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$PWD"
sha256sum -c imports.sha256
for m in Powered Source Joint PairCheck Wave RegisterCheck Traces LayerCheck; do
    lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
bash verify.sh
```

Author checks used cached native dependencies and targeted builds. No full repository build is claimed. CountCheck and Occupation passed leanchecker and explicit replay without exclusions. CountCheck has 17 theorems, 67 replayed declarations and 26 named queries (24 both permitted axioms, two free). Occupation has 34 theorems, 120 replayed declarations and 60 named queries (58 both, two Quot.sound only). The script rejects unexpected named profiles. Two CountCheck mutations and three Occupation mutations failed in proofs. The exact finite comparison tests 1080 forward and reverse steps, 216 inverse-first cases and six matched sector examples. It uses a moving outlet window and makes no infinite-time inference.

## Proof map

| Claim | Declarations in CNNA.Occupation |
|---|---|
| Actual cut gain and complementary loss | onRail, entry, transfer, cumulative |
| Two distinct incoming positions, no label two | straight, successive |
| Product occupation weights and mean | orthogonal, partition, normalized, gainCount |
| Common supply, arbitrary signal offsets | reverse, shared, localBalance, globalBalance |
| Opposite unit ports | equalDrive, response, jointWeights, overlap |
| Conditional shared reserve per fresh entry | recoverVisit, perVisit, twoVisits, singleSector, conditionalWeight |

The first response acts on a shared state throughout the evolution. The second response is a one-step sector calculation. The normalized factors and product interpretation are explicit assumptions. The counterexample does not identify a measured click with a sector, a pulse or an energy debit.
