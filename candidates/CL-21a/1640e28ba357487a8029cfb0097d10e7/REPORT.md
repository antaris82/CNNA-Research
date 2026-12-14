# CL-21a / UR02: finite Response algebra and the actual global J

## Statement and scope

Claim `1640e28ba357487a8029cfb0097d10e7`, exact baseline `7b926dd554832b47da91b2b8049150ea09e2cc73`, Lean 4.35.0, comparison Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The actual sector maps are the native anchor reminimizations of the Ω named energy completion. The classical interface is a real Hilbert carrier, a map from that completion whose range is a dense real-linear subspace, a pairing preserved through `realValue`, and continuous linear operators intertwining the actual sector maps and the actual `p3bdGlobalJ`. Existence of this interface is not presumed from an unrelated representation or claimed here.

For any finite list L of m anchor generators, there is one finite-dimensional represented subspace S, with dimension at most 2^m m(m−1), containing the range of T−T* for **every** element T of the real unital algebra those generators generate. This includes arbitrary real scalar coefficients. For any anchor, arity and fixed nonempty native branch supplied to `p3bdGlobalJ`, its represented operator J satisfies 1 ≤ ‖J−T‖ for every finite Response polynomial T. Every element of the all-anchor algebra belongs to some finite-list algebra. Consequently J lies neither in that algebra nor in its operator-norm closure. The norm-distance lower bound is sharp because 0 belongs to the algebra and ‖J‖=1. The proof does not substitute a globally invertible complex structure or use J²=−I on the ambient carrier.

## Reuse and dependencies

The exact finite orbit/span comparison `cl21_actual_finite_span`, its invariant orthogonal complement `cl21_perp_invariant`, and pairwise commutation there `cl21_perp_commute` are already integrated in `Phase3_0117.FiniteResponseWordSpan`. The finite ledger uses `p3cont_swap_budget_twice` and the existing number evaluation. `Phase3_0054.GlobalProjectorMap` gives the actual global J, native skewness, square −P and the projector's Pythagoras identity. `Phase3_0009.ProjectionLimits` gives the pair unit realization and its even-to-odd quarter turn; `Phase3_0006.ChainHilbert` gives exact unit and cross-pair values. The proof does not import the CL-21b candidate and does not infer a uniform estimate for all words from that different fixed-bank approximation problem.

## Derivation and countercheck

S is the span of the represented native CL-21 finite list of orbit generators. Transport of the orthogonal complement is done before any algebra induction: the orthogonal residual of a represented native vector is still in the dense linear image, since S is inside that image. Apply the native projection invariance and commutation to the residual, then pass by density to the closed/composed equations. This is stronger than merely knowing an operator relation on an arbitrary dense set, which need not intersect a fixed perpendicular densely without a correction argument.

The represented generators are self-adjoint by native pair transport. On S-perp they preserve the space and commute. The `Algebra.adjoin` induction first transports preservation, then commutation with the entire generated algebra on S-perp, then identifies the adjoint of each polynomial with the polynomial there. The skew difference therefore has range orthogonal to S-perp and hence in S. The explicit estimate counts all list entries rather than asserting independence; for m=0 and m=1 the bound is zero, consistently with scalars and a single self-adjoint projection.

The actual J maps each even native increment to the next odd unit. Each finite set of such even units spans an isometric bank for J because its image family is orthonormal. Choose one more even unit than dim S. On its span the skew difference of T has a nonzero kernel vector. There, the skew difference of J−T acts as 2J, so the operator norm of J−T cannot be less than 1. This works even though the bank projection may differ from the ambient identity. Separately, the native identity J²=−P and its skew relation give ‖Jx‖²=‖Px‖² on the represented image, and native Pythagoras bounds this by ‖x‖². Density transports the bound; the lower gap against the zero polynomial then gives ‖J‖=1. The norm statement does not constrain strong or weak approximation.

## Primary sources

V. Moretti and M. Oppio, “Quantum theory in real Hilbert space: how the complex Hilbert space structure emerges from Poincaré symmetry,” [author preprint arXiv:1611.09029v4](https://arxiv.org/pdf/1611.09029), Theorem 4.3(a,b), p. 33; Rev. Math. Phys. 29 (2017), 1750021, [DOI](https://doi.org/10.1142/S0129055X17500210). Checked their hypotheses of a Wigner elementary relativistic system and nonnegative squared mass and their conclusion about the polar complex structure in the von Neumann algebra and its commutant. The present assertion concerns a different partial complex structure and a different operator-norm algebra; it is not a contradiction and supplies no Poincaré hypothesis. Halmos's [Two Subspaces](https://doi.org/10.1090/S0002-9947-1969-0251519-5), Theorem 2, is relevant to pairwise projection geometry, not the finite-support/rank bound for this Ω family.

## Implementation and build evidence

Isolated files `FiniteResponseSkew.lean` and `GlobalJNonmembership.lean`. In a detached worktree at the exact claim baseline, used the repository's pinned Mathlib bridge package and targeted build of `Bridge.RealEvaluation`, `Phase3_0117.FiniteResponseWordSpan`, `Phase3_0054.GlobalProjectorMap`, `Mathlib.Analysis.InnerProductSpace.Adjoint`, `Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional` and `Mathlib.Analysis.InnerProductSpace.PiL2` (3527 jobs with cache reuse). Replayed both files with `lake env lean --root=<source-dir> -o <output>/<module>.olean <source-dir>/<module>.lean`, setting `LEAN_PATH=<output>` for isolated imports. Then ran `lake env lean <source-dir>/Check.lean` and recorded the 15 public axiom probes: only propext, Classical.choice and Quot.sound. All final commands returned 0; prior draft iterations corrected elaboration and linter issues. No full production build or integrated verification.

## Result and remaining obligations

Candidate resolves the conditional rank, algebraic nonmembership and operator-norm exclusion obligations. The real representation and extension interface remain explicitly required; CL-23 already tracks the carrier construction. No new blocking follow-up was identified. The proof does not derive a central complex structure, physical dynamics, compactness of every skew part in the norm closure, or a W*/strong-closure statement.

## Integration and paper placement

Register only in the comparison layer after independent review and update UR02 using the common finite support and the sharp gap for the actual J. Keep the native orbit result and native square −P as separate linked evidence. Do not equate this argument with the G708 whole-carrier identity-square exclusion or with CL-21b's bank target.
