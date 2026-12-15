# CL-23 — Exact formal remainder after independent review

## Statement and scope
The independent review reopened CL-23 for proof coverage, not for a counterexample to its carrier construction. The verified source of the previous attempt remains sealed at `candidates/CL-23/750b3db12c094864b6c10e8707029dcc/`. This follow-up registration does not claim that the remaining Lean endpoints are proved.

## Reuse and dependencies
Use `omega_complex_seed_rankOne`, `omega_complex_nonzero_cyclic` and `omega_complex_normClosure_commutes_mod_compacts` from `OmegaEdgeCStarCore.lean`, and the actual edge-Hilbert realization and scalar commutant from the same sealed candidate. The Christened operators in the remainder are the same represented sector projections, not arbitrary operators from the bicommutant. The pinned Mathlib source has `InnerProductSpace.adjoint_rankOne`, `Mathlib.Analysis.Normed.Operator.Compact.Basic` and normed rank-one operators; no matching postliminal definition was found in the pinned `Analysis/CStarAlgebra` subtree during the initial search. That is not an assertion that the whole library lacks an equivalent API.

## Derivation and countercheck
Let L be the represented algebra, A its norm closure, and K the compact-operator ideal. For the unit seed v, multiply its rank-one projection on the left by S and on the right by the adjoint of T, with S,T in L. One obtains exactly the rank-one operator with left vector Sv and right vector Tv. Both vectors range densely by cyclicity. The operator-norm estimate for replacing x,y by x',y' is bounded by norm(x-x') norm(y) + norm(x') norm(y-y'). Thus each rank-one operator lies in A. Finite sums and operator-norm approximation then give K inside A. The approximation can be proved without a general Banach approximation axiom: cover the compact closure of the unit-ball image by a finite epsilon-net and project onto the finite-dimensional span of its centers. The projection error on the whole unit ball is at most epsilon. A finite-dimensional orthonormal basis of that span gives a finite sum of rank-one maps for the projected operator.

The previous kernel result says every commutator of elements of A is compact. Once K is included as a closed two-sided ideal, forming the quotient proves commutativity there. It is not enough to substitute the ambient bicommutant for A. For the GCR criterion, a nonzero irreducible star-representation of A either kills K and factors through an abelian quotient, or its restriction to K is nondegenerate and irreducible. For the second claim the closed span of the image of K is invariant under A, hence all of the space. A projection commuting with the restricted ideal then commutes with A on that dense span, by the ideal property. In that case the irreducible image of K is the compacts. In the first case irreducibility is one-dimensional. This checks the mathematical proof route; no Lean claim replaces the exact quotient or representation endpoints.

## Primary sources
R. V. Kadison, “Irreducible Operator Algebras,” PNAS 43(3), 273–276 (1957), [original paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC528430/), [DOI](https://doi.org/10.1073/pnas.43.3.273). The transitivity theorem is comparison context; the seed sandwich above uses the weaker already-proved dense orbit property and does not invoke the full transitivity theorem.

## Implementation and build evidence
No new Lean source or compiler result for this attempt. The previous owner replay and its evidence remain bound to the previous candidate, not to this scope note.

## Result and remaining obligations
Required blocking follow-up: `CR-dot-ebd99617be38475ba8f87b028d75ccef`, published at `9017390a90da6d9707bb6ea95924df6c17571535`. It is a single chained obligation (compact inclusion, quotient commutativity, irreducible-image/GCR consequence). Keep CL-23 partial until the required formal evidence exists and has passed the independent roles.

## Integration and paper placement
P13–P16 classical comparison only. The future integration must retain existing carrier proofs and link the exact new endpoints; no physical, native or paper-release claim.
