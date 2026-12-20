# CL-240: exact finite agreement and escape without a strong limit

## Statement and scope

Claim `05c00fb3b2ca4ff4a3bd597b3d324b30`. Pre-claim main `2f24d79d23fea7c9ca950aa01a0adfcd7a6aa0f4`; isolated claim source `6dd80c6b7749c9bcaca0e6a64329d5e7a1ae7a3e`; Lean 4.35.0. On the named completed Ω-energy carrier, any finite list of adjacent Response tests has a common unit-energy preparation, uniformly in the tested arity triples. The explicit witness sequence tends weakly to zero while retaining unit energy and has no strong limit along any index sequence tending to infinity. In the growing ordered views no single unit satisfies all tests. A nonnegative global cost J admitting the specified one-sided uniform approximation on the unit sphere has arbitrarily small values on these witnesses. If its zeros detect agreement at all sites, the infimum is zero and is not attained.

## Reuse and dependencies

The exact draft closure appears in `support.tsv`. `FiniteEscape.tail/finite/read_bound/weak/no_strong_subsequence` establish the geometric witness and convergence. `EscapingAgreement.finite_tail/finite_vs_all/escape/tend_zero/no_minimum/nonuniform` bind the actual adjacent tests and give the conditional conclusions. `GlobalConflict.only_zero` supplies the separate global obstruction, also the subject of CL-239. `EscapingUnitTolerance` adds a direct finite witness, the exact one-unit gap on an entire tail for each local approximant, failure of every subunit tolerance, and an endpoint combining arbitrarily small values with nonattainment. No replacement definition of the energy, location or Response is introduced.

## Derivation and countercheck

Proof authors: ChatGPT and Dot. ChatGPT provided the pinned Paper H draft chain and core proofs in `FiniteEscapeDraft.lean`, `EscapingAgreementDraft.lean`, and `GlobalConflictDraft.lean` at revision `48d61d2d044844c3ef486887dac4d04d940f2f2e`. Dot authored the exact unit-gap and strict tolerance endpoints, combined statements and isolated replay. No independent review decision is implied.

An outward anchor eventually contains every root of a fixed finite list and the parent of each tested child. The unit edge placed above that anchor lies outside each tested cone. Both turns fix it and the tested projections vanish. Its pairing with any fixed vector is bounded in square by the latter vector's residual energy beyond the outward anchor; that residual tends to zero. A strong subsequence along growing indices would therefore have limit zero, contradicting its constant unit energy. This is failure of compactness on the actual carrier, not disappearance of energy.

For each requested dyadic tolerance k, the uniform approximation hypothesis first provides one index j working for every unit, not an approximant chosen separately for each input. Then its finite list provides a tail on which R_j is zero. Nonnegativity and the bound give small J on that whole tail. Any minimizing unit would have zero cost and hence pass every site, ruled out by the existing all-site obstruction. For native energy and each R_j the residual is exactly one on that entire tail, not merely positive on a selected counterexample; any tolerance below one therefore fails. The exact gap needs only vanishing of that single R_j on its finite list, not nonnegativity or a monotone sequence of approximants.

## Primary sources

Friedrich Riesz, *Über lineare Funktionalgleichungen*, Acta Math. 41 (1918), 71–98, [original scan](https://history-of-approximation-theory.com/fpapers/rie1.pdf#page=6), p. 76. Checked the continuous-function example following the two auxiliary lemmas: on the constrained sup-norm unit set, functions can approach the integral bound without attaining it, since attainment would require absolute value one throughout despite a prescribed zero at an endpoint. This is an example of a sharp value without a realizing vector, not a proof of the Ω result: the spaces, tests, and mechanism of escape differ.

## Implementation and build evidence

Direct import: `EscapingAgreementDraft`. Run with pinned Lean and Lake on PATH in the isolated claim checkout: `bash <candidate directory>/replay.txt`. It validates each support SHA-256, builds the registered dependencies, compiles all unsealed support and the candidate, runs `leanchecker -v EscapingUnitTolerance`, and probes all selected constants, including private and generated auxiliaries. The temporary meta code probes the environment only and is neither registered nor imported by the candidate. See `build.log` and `axioms.log` for actual evidence.

## Result and remaining obligations

Resolved at the specified CL-240 scope, awaiting independent review. The strong-limit obstruction concerns indices tending to infinity, not a repeatedly selected fixed witness. Finite agreement is obtained by passivity and does not guarantee nonzero signal in any specified detector or cut. The nonattainment statement is conditional and supplies no intrinsically selected cost, compactness condition, physical clock or dynamics. The full energy is a separate counterexample to the required uniform approximation. No additional blocking obligation is needed for this scope.

## Integration and paper placement

Place under Paper H, frustration: after the fixed-row global obstruction of CL-239 and before transport comparisons. Reuse exactly identical registered support by verified path and digest. Any release requires exact registered build/export and independent receipt. The tree locates probe edges; actual energy and measured responses belong to the common Ω-Response carrier.
