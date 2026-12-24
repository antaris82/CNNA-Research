# Proposition D.3 in Lean 4.35.0

This is a proof map for PE-20261224-R2. The modules use TreeN, TreeR QStar and the existing receiver in OmegaHaarNamedEnergyCompletion. They are research sources. There is no Mathlib import and no formal axiom for algebraic separation.

## 1. Local time window

In CNNA.PaperEWaiting, the letter G denotes the normalized gain called g in the paper. The Lean variable g is a lateral site. Write λ = 1 + 2κ, κ > 1, and suppose G ≥ 1 and 0 < v ≤ 1.

* [D3Window.lean](D3Window.lean) proves the polynomial step and the inequality λ^j x₀(1 − xⱼ) ≤ xⱼ for the iterated lamp reading. Theorem window encloses the partial response after m renewals between two explicit excess tests. The proof uses the native polynomial certificate checker.
* [D3Start.lean](D3Start.lean) proves excess_order, full_iff, release_iff and service_window. For any previous list xs and any m ≥ 1, feed y = (mass xs + 1)P + Pv to the actual service predicate and put G = KP. The test 2Gλ^m v < 1 rules out release. The test (κ − 1)λ^m v ≥ λ implies release, including equality. Here P is the historical writer conversion. The statement describes an excess above that mass, without assuming that arbitrary earlier states are settled.
* A start needs one last H13 held update after the permission threshold. The number of renewals until the threshold and the number of extra ticks differ by one. An H12 source pause may instead be zero for an immediate completion.

## 2. Passing to frequencies

* [D3Cesaro.lean](D3Cesaro.lean) proves order for coded predicates, partial sums and means using the historical LagCesaro construction. Codes requires a witness of the indicator at each index. It does not decide equality of arbitrary real readings.
* [D3Frequency.lean](D3Frequency.lean) defines the inner excess test, actual partial lamp and outer excess test on the same input sequence. Theorem frequency orders their counts for every prefix, proves convergence of the middle average to x and places x between the two outer means. The event is the partial lamp at a positive start. Its H13 reading applies for m ≥ 1. Use zero for indices with no start.
* Hypotheses include the three codes, means for both window tests and ArcBounds for the middle event. ArcBounds supplies upper and lower sequences with means approaching x and is a substantive approximation hypothesis. It is not derived by the comparison theorem. The paper constructs the relevant sets as arcs on each parity and compares their lengths with the two widths. A native construction on the actual orbit, including the endpoint rules and two-sided length bounds, remains open.

## 3. The common deadline

In CNNA.PaperEWaiting.Schedule, start k v means that some contact in block k starts with excess v. It is a relation, so the abstract deadline comparison does not select a distinguished arm.

* [D3Schedule.lean](D3Schedule.lean) and [D3Deadline.lean](D3Deadline.lean) use legality (all starting excesses in (0,1]), gains κ > 1 and G ≥ 1, and two hypotheses for every q ≥ m. Separation bounds all starting excesses in blocks k < 2^q from below by A^(−q). Hits gives at least one such excess below B^(−q). Here A and B exceed one.
* Theorem logarithmic_band supplies positive native integers b,c. For each H ≥ 2^(b(m+1)) there is n > m with 2^(bn) ≤ H < 2^(b(n+1)). Every deadline t ≤ n leaves some lamp partial. Every t ≥ 1 + c(n+1) stores and saturates all starts. Consequently any least common completion time lies strictly above n and at most at the latter bound. The theorem does not posit a decidable minimization algorithm for arbitrary real data.
* [D3LateHit.lean](D3LateHit.lean) uses the historical two-arm ledger, including contact_interior and total_after_zero. Under the existing child parameter, even_transfer turns a near-even endpoint into a real late start in one of the two arms. If k+1 = 2j, each final dose is less than j+ε and each late increment is at least ε, some late crossing has remainder strictly between zero and ε. Theorem hits_of_even transfers quantitative returns to Hits for LateStart. The small excess need not belong to the same arm at all horizons.
* What is missing is a native derivation of the quantitative returns and the nearby dose bound, the inverse-power lower bound for all actual starts, and the final link between the two-contact stream, its least common pause and the abstract comparison. The paper uses pigeonholing only for the lower time bound. The upper time bound uses [Ouaknine and Worrell, Corollary 6, p. 11](https://www.cs.ox.ac.uk/james.worrell/simple-eff.pdf). No numerical separation exponent is asserted.

## Reproduction

Use the edition source ZIP and its replay_d3.py as described in the edition README. The targeted build compiles the seven files above and their 220 study dependencies against an existing production build. Study source hashes and direct study imports are in [deps.tsv](../verification/D3/deps.tsv). Axiom inspection covers every constant in the seven modules, including generated declarations. This scope excludes unused historical files and proves no interpretation as a material click.
