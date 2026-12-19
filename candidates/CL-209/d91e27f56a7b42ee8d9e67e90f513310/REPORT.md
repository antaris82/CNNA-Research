## Statement and scope

CL-209, claim d91e27f56a7b42ee8d9e67e90f513310. Exact source main ba4797e714ef05ee119d2fa0842c826db12b6d04 and event-only reservation a41dd999776b2625bfd4d2b1c41b7fa4af2950a0 (tree 1d2db74a15b5022cda374c44c57629f17b250986); Lean 4.35.0. For every actual R249 reference arity b, every nonnegative pair of rational observation times t,u, write m(t) for the existing root-free chord sample count. Then m(t+u) is m(t)+m(u) or its successor. A single rational squared comparison decides whether the extra round occurs, including equality. For any one fixed bank of actual Response pairs, its primitive word for the single interval is exactly the concatenation of the separately sampled words, with at most one bank round appended. On every vector of the same completed named Omega energy carrier, the squared displacement between the two evolutions is either zero or exactly the squared displacement of that vector under one bank round. No disjointness is needed for this word and energy identity; the one-round error can depend on the bank and the input.

## Reuse and dependencies

The exact sealed support sources and hashes are given in support.tsv. RationalChordSampler.sample_square_certificate and sample_until_not_next supply the clock bounds; ParallelClockWord.issuedCuts, repeatOp, and repeat_pair come from the earlier actual primitive bank. Phase3_0199.GenesisFoilAdjacentTransport supplies the physical-carrier chart and actual R249 rational defect data. CLOCKS.md §1 has the count, and §4 notes that rounding need not give a group on arbitrary sequences. Searching the native modules, staged Paper H drafts and prior CL-209 packages for tick/chord addition, carry, and composition defect did not locate this bound for this sampler and actual word. Other similarly named mixed-axis comparison defects are not this statement.

## Derivation and countercheck

The old certified half-open tick interval gives a lower bound and the impossibility of reaching the next read. Squared-order reflection gives a weak upper bound on the same completed carrier, without using excluded middle on reals. Add the separate lower bounds to exclude too few ticks. For too many, compare to the sum of the two next reads; cancel the second read using its weak upper bound, contradicting the first time's original certified exclusion. Use the existing square certificate at t+u to decide the two remaining cases. Repeat the same lawful bank word and use preservation of the pairing to identify, not just bound, the energy error in the carry case. The paired evaluations and their difference are on the same Response carrier.

control.py independently computes the exact two-by-two rational R249 matrices in the unnormalized Gram basis for arities 2 through 18. It checks both the exact word action and its discrepancy energy. For binary reference and a binary lane, t=u=1 have separate counts zero but direct count one, and that step is nontrivial on the active chart. Taking t=u=1/2 instead gives no carry. These concrete controls are executed exact rational calculations rather than separate Lean theorems.

## Primary sources

Project primary source: Paper H CLOCKS.md §§1–2 and 4 at the audited revision. Sections 1–2 specify the chord sample and actual primitive bank; §4 explicitly distinguishes the continuous action on its constructed comparison algebra from the general finite rounded-time composition. https://github.com/antaris82/CNNA-Research/blob/ba4797e714ef05ee119d2fa0842c826db12b6d04/knowledge/reports/PAPER_H/CLOCKS.md

External comparison: Mischa P. Woods, Autonomous Ticking Clocks from Axiomatic Principles (2021), DOI 10.22331/q-2021-01-17-381, Eq. (8)–(9) and the numbered ticking-clock conditions. The time-invariance of an already defined channel register is not the additive-time property of this rational sample count or a derivation of a register. This candidate claims no general novelty of the floor inequality. https://doi.org/10.22331/q-2021-01-17-381

## Implementation and build evidence

ChordCountComposition.lean is an isolated native module. The key endpoints are sum_bounds, sum_exact_or_one_more, carry_iff_square, composition_word, repeat_distance_energy, and composition_error. replay.txt verifies the support hashes, builds only pinned dependencies, recompiles both support sources and the candidate, runs leanchecker, enumerates every constant of the candidate with Lean.collectAxioms in a temporary external audit, and runs an independent exact-rational control. build.log and axioms.log retain the outputs. No rule relaxation, native_decide, or production import of Lean.

## Result and remaining obligations

Partial CL-209: certified composition, and sharp conditional one-round error, for nonnegative rational sample times. The bank and sampling parameter are chosen. No physical time, adaptive switching law, signed/irrational extension, or continuum/covariance theorem is asserted. The existing CL-209 continuum and covariance requirements remain open and are not duplicated as separate tasks. On a bank where one-round displacement tends to zero on the designated vectors, this result reduces the separate rounding-composition check to that one-round estimate; it does not supply convergence of the evolution itself.

## Integration and paper placement

Paper H, directly after the chord count in CLOCKS.md §§1–2, with a cross-reference at §4. Integrate only after independent verification and only after the two unchanged supporting sources are integrated or provided in the same approved dependency scope. The result is a finite native statement about the actual primitive words and their named Response carrier, not about a smooth metric of the underlying tree or a physical clock.
