# CL-13 / P48: bounded native real count bridge

## Statement and scope

Claim `d782e3f524ef4924abfc572d996f73e7`, baseline `5b9d35a3d250e7c90e7d6da1a0518efc4ee8f5dc`, Lean 4.35.0. For a finite list of native real inputs, take nonnegative rational representatives with certified two-sided per-entry errors. Let E be their sum, A the sum of the native real inputs without the initial reserve, and N the existing rational train count with a rational initial reserve r in [0,1). Then |N−A| < 1+E (encoded as two strict real inequalities). If [r+A−E,r+A+E] is contained in the same half-open integer bin [m,m+1), the count is exactly m. Any pair of representative lists satisfying that condition for the same m, with possibly different budgets, gives the same count. At true input 1 and zero initial reserve, every dyadic precision admits two valid representatives whose counts differ.

## Reuse and dependencies

`Phase3_0183.GenesisDRPCountBridge` supplies the actual rational `ffDRPCountTrain` and its exact balance, including the final reserve in [0,1). The previously existing rational bracket is weak and does not compare genuine `TreeR QStar` data with its certified rational representatives. `Phase3_0206.GenesisDRPResidualCoupling` supplies exact rational count/reserve uniqueness and the exact dyadic unit-step witness. `TreeAnalysis.CompletenessStrength` supplies two-sided `TreeR.RClose` and `TreeR.exists_rat_close`. The real bridge uses these implementations, not a second counting algorithm. The exact Prop-level real drain already present under CL-13a is the stronger LPO contract and is not imported. The existing same-cut and parallel detector machinery is not a dependency.

## Derivation and countercheck

Induction adds certified errors under the real sum. Nonnegative inputs admit a nonnegative rational representative list at each dyadic precision: at each entry replace a negative rational approximation with zero, preserving both comparison inequalities. Existence is finite and Prop-valued. If Q is the rational input sum and u the final reserve, N+u=r+Q. Thus −1<N−Q<1 strictly, as r and u both lie in [0,1). The real sum enclosure supplies the remaining E. For robust counting the representative cumulative sum lies in the same bin as the whole enclosure. Subtract the certified lower integer m there: this gives another rational representation with residual in [0,1), and the native uniqueness theorem identifies N=m. The lower endpoint may coincide with m; the upper endpoint must be strictly below m+1. At true input 1 the rational singleton representatives 1−eps(k) and 1 satisfy the same error certification but give counts 0 and 1. This refutes unconditional representative independence for this counting procedure, not the existence of every other bounded-error rule. The exact rational Python controls include empty sequences, nonzero initial reserve, asymmetric entry errors, and boundary pairs; these are tests, not proofs for arbitrary TreeR inputs.

## Primary sources

Fred Richman, “Real numbers and other completions,” Mathematical Logic Quarterly 54 (2008), 98–108, [DOI](https://doi.org/10.1002/malq.200710024), [author preprint](https://citeseerx.ist.psu.edu/document?doi=3c86272946f34a0d0563e502dced73a2b3a7bb5c&repid=rep1&type=pdf), §1, preprint p. 2, and §2, preprint p. 5, Lemma 1. The source distinguishes finite-tolerance approximations from selecting a whole sequence and proves that a point in a regular family at tolerance q lies within q of its completion element. The present finite-list Prop witness is compatible with that distinction; the paper does not supply the DRP train balance, bin lemma or threshold counterexample.

## Implementation and build evidence

One isolated source module, `GenesisDRPRealCountBridge.lean`. In a detached worktree at the exact claim baseline, a targeted `lake build +Phase3_0206.GenesisDRPResidualCoupling +TreeAnalysis.CompletenessStrength` passed (31 jobs); then `lake env lean --root=<candidate-root> -o <output>/GenesisDRPRealCountBridge.olean <candidate-root>/GenesisDRPRealCountBridge.lean` replayed the module. `Check.lean` probes all 11 public entries via `LEAN_PATH=<output> lake env lean <candidate-root>/Check.lean`; only propext and Quot.sound appeared. `build.log` and `axioms.log` are actual outputs. Draft iterations corrected elaboration issues; final candidate replay produced no diagnostics. No Mathlib, Classical.choice, native_decide, or sorryAx. No full production build on the proposed integration.

## Result and remaining obligations

Candidate resolves the bounded-error and representative-dependence obligations of CL-13. No new blocking child was identified. Exact unrestricted real-to-count extraction is not claimed; the restricted Prop-level existence question is already tracked and answered under CL-13a. The integer is a rational accumulator output, not a physical event, threshold law, or calibration of Ω-response energy to observed counts. Independent review, integration and integrated host validation are outstanding.

## Integration and paper placement

After independent review, place the native module after GenesisDRPResidualCoupling, preserving Paper E/P48's separation between approximation and exact real drain. Register the strict 1+E error, conditional count invariance and every-precision boundary obstruction independently of the physical selection question.
