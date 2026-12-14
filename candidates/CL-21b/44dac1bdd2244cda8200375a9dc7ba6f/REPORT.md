# CL-21b / UR04: stable finite primitive-word obstruction

## Statement and scope

Claim `44dac1bdd2244cda8200375a9dc7ba6f`; baseline `db32e8707964ee64d0b2de47dc5b8f320c98a7fb`. Lean 4.35.0, comparison Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The actual native word is a list of primitive anchor reflections of length L. In a compatible real inner product realization its forward and reversal evaluators W,R are continuous linear maps. The comparison map from the native named completion preserves the scalar-evaluated energy pairing; its range is a dense real linear subspace, and it intertwines both exact evaluators. Those are explicit interface hypotheses, not a purported construction of the CL-23 representation.

In that realization R is the adjoint of W in the inner-product identity, W is norm preserving, and the range of W−R is contained in an explicit finite-dimensional span of dimension at most L(L−1). For each k, take the actual first 4k normalized native chain increments at one fixed nonempty branch word and one fixed anchor, grouped into consecutive ordered quartets. The represented bank has dimension 4k. Its specific block quarter turn J operates as (v₂,−v₁,v₄,−v₃) in each quartet. If there is a uniform input-relative error ε≥0, ε²<2, for W versus J on this bank, then
4k ≤ rank(W−R) ≤ L(L−1).
The norm error is measured in the ambient represented carrier and compares the genuine word with the bank action; W need not preserve the bank.

## Reuse and dependencies

The exact word/reversal support certificate is `Phase3_0117.WordBudget.p3cont_word_reverse_support`; `p3cont_swap_budget_twice` gives the length L(L−1), transported by the existing `Bridge.NumberEvaluation.count`. `p3dn_word_pair_inverse` and `p3dk_primitive_word_pair` provide native adjoint pairing and isometry; `Bridge.RealEvaluation.realValue` and injectivity transport scalar equalities. Bank units are `Phase3_0006.ChainHilbert.p3fUnitIncrement`, with its existing self and distinct-pair lemmas. The quartets extend the actual first frame `p3fFrame4` by using disjoint consecutive units. The signed coordinate convention is the one in `Phase3_0006.ComplexLie.p3f_frame4_complex_apply`; the candidate defines it on the whole finite bank in the represented orthonormal coordinates and proves its coordinate, square, and norm identities. It does not import or identify a separate global J. The prior UR04 analysis states the rank calculation but the existing native word module does not claim it; CL-21 gives a different finite algebraic spanning result and is not modified.

## Derivation and countercheck

Transport the native reversal directions to the represented space and take their finite real span S. For a represented native input, put z=(W−R)x; its orthogonal residual v=z−P_S z is still in the comparison map's range, since this range is a linear subspace containing z and S. Testing the native certificate against a native preimage of v gives ⟪v,z⟫=0. Orthogonality to P_S z then gives ⟪v,v⟫=0, hence z∈S. Since S is closed and W−R continuous, density extends containment to all represented inputs. This avoids the invalid shortcut that density alone guarantees enough native test vectors orthogonal to S. Counting the directions is an upper bound; dependencies, repeated directions and cancellation may reduce actual rank.

The approximation lower bound is an independent kernel test. For a bank vector x in the kernel of W−R, the inner-product identity makes ⟪Wx,Jx⟫=⟪WJx,x⟫. By W's isometry, J's isometry and J²=−I, the two squared errors at x and Jx then sum to 4‖x‖². The error assumption bounds that same sum by 2ε²‖x‖², forcing x=0. Thus the restriction of W−R to the bank injects into its finite-dimensional range. The identity map has zero skew rank and squared error exactly 2‖x‖² on this very bank; it is the empty reflected word. This checks that the strict threshold cannot be replaced by a weak one for k>0. No inverse assertion or sufficiency of the length bound follows.

## Primary sources

P. R. Halmos, “Two subspaces,” Trans. AMS 144 (1969), 381–389, [original PDF](https://www.ams.org/tran/1969-144-00/S0002-9947-1969-0251519-5/S0002-9947-1969-0251519-5.pdf), Theorem 2, pp. 384–385, and the commutant paragraph immediately following: checked the joint block representation of two projections and the explicit operator multiplication on that block. It is context for pairwise projection geometry, not a source for the Ω native finite reversal certificate or the many-word stable bound. The actual rank and error argument here is explicit and source-bound; no novelty claim.

## Implementation and build evidence

One isolated comparison module `StableWordBudget.lean`. In a detached worktree at the exact claim baseline, with the pinned Mathlib package and reused build artifacts, ran in `CONTINUUM_RESEARCH/MATHLIB_BRIDGE`: `lake build +Bridge.RealEvaluation +Phase3_0117.WordBudget +Phase3_0006.ChainHilbert +Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional +Mathlib.Analysis.InnerProductSpace.PiL2` (3455 jobs, exit 0); then `lake env lean --root=<source-dir> -o <output>/StableWordBudget.olean <source-dir>/StableWordBudget.lean` (exit 0, no diagnostics). With `LEAN_PATH=<output>` set, `lake env lean <source-dir>/Check.lean` probed all 16 public entries (exit 0; only propext, Classical.choice and Quot.sound). The raw outputs are included. Draft iterations fixed elaboration and linter issues. No full production build, fresh full cache rebuild, or integration is claimed.

## Result and remaining obligations

Candidate resolves the conditional rank transport and stable word budget of CL-21b on the selected actual-coordinate bank. The compatible representation hypotheses are stated in full; their actual realization is a separate CL-23 obligation, not a new duplicate. No new blocking follow-up discovered. The result does not identify this finite bank turn with `p3bdGlobalJ` or with an infinite identity-off-bank extension. It does not establish a uniform essential-norm result for those other operators, sufficient word synthesis, or physical dynamics.

## Integration and paper placement

Register only in the pinned Mathlib comparison layer after independent review. Bind UR04 and related word-budget discussion to `actual_word_skew_rank_budget` and keep the exact finite certificate native. Record the operator interface and the distinction from CL-21a's global nonmembership obligation. No native production import change.
