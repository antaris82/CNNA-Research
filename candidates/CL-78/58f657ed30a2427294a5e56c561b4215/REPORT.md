# CL-78 — Existing native count-zero equivalence

## Statement and scope

Claim `58f657ed30a2427294a5e56c561b4215`; base `469cccd6e5177c5287e35aa4cc3bbeb68ada521f`; reservation commit `0478c96390cf3315e60758f325be83f4178f92e3`. Native Lean 4.35.0. For every intrinsic arity `b : TreeN` and Boolean selection `A : Child b → Bool`, `LocalStar.cnt b A = TreeN.zero` holds exactly when every selected alphabet position has `A i = false`. There is no nonemptiness, ordering, or distinctness premise on the input. The declaration is already present; this submission contains no new production Lean theorem.

## Reuse and dependencies

The exact endpoint is `LocalStar.cnt_eq_zero_iff`, [Foundation.Algebra, lines 318–337](https://github.com/antaris82/CNNA-Research/blob/469cccd6e5177c5287e35aa4cc3bbeb68ada521f/Foundation/Shared/Foundation/Algebra.lean#L318-L337). Its signature includes both directions on the existing `LocalStar.cnt` with `TreeN` result. `LocalStar.anyC_false_iff` is a related Boolean existence endpoint, not a substitute for the count statement. Registered source search found the exact count theorem already used in Classification, Operators and PermutationClassification; for example `Classification.lean:127` rewrites between the count and the existence test. The CL-78 record labels dependency reduction optional; it does not demand changing the proof.

## Derivation and countercheck

`sumC_ind` identifies the finite QStar indicator sum with the image of the intrinsic count. If the count is zero, every nonnegative indicator is zero by `sumC_eq_zero_nonneg`; a true flag would have indicator one. Conversely, all-false flags make the sum zero, and injectivity of the QStar cast gives zero in TreeN. The rational bridge is a proof dependency only, not a premise of the theorem. There is no cancellation between positive and negative summands because the indicators are exactly zero or one. Empty arity is included in the universal statement. The exact equivalence and each of its two directions were separately elaborated against the registered source.

## Primary sources

For comparison only, the pinned upstream [Lean 4.35.0 source, Init/Data/List/Count.lean](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Data/List/Count.lean), `List.countP_eq_zero`, expresses the corresponding result for Boolean selection on a finite list using Lean's built-in Nat. This is not a dependency, and it is not the intrinsic Child-indexed theorem. The primary evidence for the requested native statement is the exact project declaration and local replay above; no novelty or external peer review is claimed.

## Implementation and build evidence

Unchanged registered source. `lake build +Foundation.Algebra` exited 0 (20 targeted jobs). The typed examples and the `#print axioms` query in `statement_probe.txt` were copied to a temporary Lean file and replayed with exit 0. The output shows only `Quot.sound` for the actual endpoint, with no classical choice or sorry. `build.log` records the source fingerprint and toolchain; `axioms.log` records the checked signature and axiom result. Repeat with `bash replay.txt <absolute-candidate-path>`. No registered audit module was added.

## Result and remaining obligations

Already proved, with fresh Lean replay. Recommend `no_lean_change` and independent verification of the existing result. The possible direct TreeN proof is an optional dependency refactor, not a missing mathematical obligation; no child or duplicated theorem is warranted. No integration receipt or closure is claimed by this submission.

## Integration and paper placement

Leave the Foundation source unchanged. Review may record the existing declaration and exact source evidence against CL-78. The inventory labels F182/F183 are not presented as separate released paper claims or invented catalogue record IDs.
