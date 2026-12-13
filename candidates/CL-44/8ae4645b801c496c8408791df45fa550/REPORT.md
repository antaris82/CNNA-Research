## Statement and scope

CL-44 / P47, native base `8cc30cc44d43721e006a4849746e3e5d7b238c2e`. For an arbitrary proposition $P$, let $S_P=\{0\}\cup\{1\mid P\}$ in `TreeR K` for `TOField K`. Existence of a bare `IsLUB` is equivalent pointwise to $\neg P\lor\neg\neg P$. In contrast, `Nonempty (SupData S_P)` is equivalent to $P\lor\neg P$. Quantifying over $P$ yields the respective weak and full excluded-middle schemas. Neither schema is postulated, and the two-point result is not a converse for arbitrary bounded subsets.

## Reuse and dependencies

Single import `TreeAnalysis.SupremumScope`. Reuses its `IsLUB`, `IsUpperBound`, `zero_lt_ofQ_eps`, `ofQ_eps_succ_lt`, and the threshold mechanism in `wlpo_of_unrestrictedLUB`; that theorem concerns binary sequences and does not provide either pointwise equivalence here. Reuses `SupData` from `TreeAnalysis.CompletenessScope` and `TreeR.le_of_not_lt` / `TreeR.not_lt_of_le` from `TreeAnalysis.RealOrderApartness`. No second real order or approximation structure is introduced.

## Derivation and countercheck

Cotransitivity splits a candidate LUB into one that is strictly above a positive dyadic bound or strictly below a dyadic bound at most one. In the first branch, assuming $\neg P$ makes zero an upper bound and contradicts leastness, giving $\neg\neg P$. In the second, a member at one contradicts the upper-bound property, giving $\neg P$. Conversely, if $\neg P$ then zero is least. If $\neg\neg P$ then a purported upper bound strictly below one would imply $\neg P$; stability of non-strict order therefore makes one least, without extracting $P$.

For witnessed data, one sample at precision index one already suffices. If its membership proof exhibits one, it supplies $P$. If it exhibits zero, the upper approximation is at most that precision, strictly below one, so one cannot be a member. Conversely, a decision for $P$ gives constant exact upper bounds and witnesses (one if true, zero otherwise). The specializations $P=\top$ and $P=\bot$ give the expected endpoints. Replacing the witnessed-data premise by a bare bound in the positive branch is not justified: $\neg\neg P$ is not used as a witness of membership.

## Primary sources

Hannes Diener, *Constructive Reverse Mathematics*, [Habilitationsschrift](https://dspace-backend.ub.uni-siegen.de/server/api/core/bitstreams/9ca5cf5e-05a4-4eca-88f1-1835bc242fbd/content#page=11), Chapter 1 §1.1, Propositions 1.1.2–1.1.3: checked the predicate-coded set, the use of Bishop's supremum and the WLEM comparison for double-negated membership. Tom de Jong and Martín Hötzel Escardó, [*Domain Theory in Constructive and Predicative Univalent Foundations*](https://doi.org/10.4230/LIPIcs.CSL.2021.28), CSL 2021, §3, p. 28:5: checked the two-element-poset WLEM obstruction. Those are precedents for the coding method, not assertions about the native real-order/approximation interfaces. The addition here is the paired pointwise calibration in the same CNNA carrier and predicate, with explicit order and witness arguments; no literature priority claim.

## Implementation and build evidence

`TwoPointSupremum.lean` introduces `TreeR.predicateTwoPoint` and endpoints `TreeR.predicateTwoPoint_lub_iff`, `TreeR.predicateTwoPoint_data_iff`. The reserved tree and commit were matched to GitHub before investigation. Pinned Lean 4.35.0; `lake build +TreeAnalysis.SupremumScope` (32 jobs) and isolated `lake env lean <candidate>` both exited zero. See `build.log` and `axioms.log` from a probe with the exact source plus appended `#print axioms` calls. No Mathlib, classical choice, or full build.

## Result and remaining obligations

Both original equivalences are proved in isolation. No blocking child obligation is needed. Independent review and integration are pending. Nothing here turns a logical principle into a physical event-selection rule.

## Integration and paper placement

Consider a small native section adjacent to `wlpo_of_unrestrictedLUB` in `TreeAnalysis.SupremumScope`; record the exact endpoints, assumptions and case split with P47. Part B (constructive logic): one minimal predicate exhibits the difference between order-only existence and a member-bearing approximation interface.
