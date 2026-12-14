## Statement and scope

CL-68 / P80, native Lean 4.35.0. Claim base 7636ffd8a63f1574238e338c8a2faa25afd2529b; reservation 8ded707d55c7fa6374dd3e3dace18f7c54382580. For each native arity \(b\) and pair \(p,q:\mathrm{BaryPt}(b)\), a transport plan is a finite list of nonnegative rational packets, with source and target marginals exactly the original coefficient functions. Its cost is \(\sum_t m_t\,\operatorname{globalR}(u_t,v_t)\) on the existing unit-edge tree.

The candidate provides an **executable** `c68OptimalPlan p q`, with no input certificate or supplied matching. Every packet endpoint belongs to the corresponding support and the packet count is at most the sum of the cardinalities of the two positive, deduplicated supports. The pointwise, exact cut identity is
\[
  \sum_t \left|m_t\bigl(1_{e\preceq u_t}-1_{e\preceq v_t}\bigr)\right|
    = \bigl|\operatorname{realize}(p,e)-\operatorname{realize}(q,e)\bigr|.
\]
It holds also off the hull (both sides zero). Thus the plan attains exactly the existing `bdist p q`, and every competing finite rational plan has cost at least this value. This concerns the finite barycentric metric on the primitive unit-edge tree only, not Born weights, the global Response energy, or arbitrary completed measures.

## Reuse and dependencies

The sole base import is `LocalStar.BarycentricMetric`, with `realize_witness`, `bdist_witness`, `globalR_coord_sum`, `EdgeL1.abs_ind_sub`, `edgeCarrier` and the existing point indicators/deduplicated supports. `bdist_vertex` is checked in the rational regression probe; the completed metric's related endpoint `completedDist_flowL1` is neither needed nor extended. Targeted inventory search found the native edge metric and cut-coordinate formulas, but no finite rational plan with exact marginal and optimality endpoints.

## Derivation and countercheck

For an arbitrary plan, exchange the two finite sums in the marginal formula to identify the signed sum through each cut with the realized-mass imbalance. The cost is exactly the double sum of absolute **packet-wise** cut crossings on a finite common rooted hull. The triangle inequality gives a universal lower bound. If a plan has no opposite-direction crossings at any cut, each triangle inequality is equality.

The matcher uses a deepest common suffix (forward common prefix) of a positive source atom and a positive demand atom. The finite maximum searches among source ancestors including the root and accepts exactly those stations containing positive source and demand. Actual explicit slots select both endpoints. A separating cut must be deeper than their common station by suffix laminarity. If there were an opposite atom on the active endpoint's side of that cut, the cut itself would qualify as a deeper common station, contradicting maximality. Thus assigning the smaller of the two residual masses is safe. A residual atom keeps its vertex, at least one slot is emptied, and subtraction preserves equal remaining mass and the two marginal equations. The checked recursion uses native path-count fuel, sufficient because each step removes at least one slot. Inductively the current packet agrees with the sign of all later crossings, and cuts it does not cross inherit the previous certificate. This is equivalent in purpose to cancellation from leaves upward without implementing a separate tree or a real-valued optimizer.

The standalone exact comparator tested 120 finite rational pairs, their marginals, every cut and the optimum by enumeration of unit assignments on a common denominator. It is not part of the proof. Scratch kernel examples execute a two-packet sibling-to-root matching, prove optimal cost one for a half-mass sibling transport, and check its universal optimality against a competing plan.

## Primary sources

Steven N. Evans and Frederick A. Matsen, *The Phylogenetic Kantorovich–Rubinstein Metric for Environmental Sequence Samples* (2012), JRSS B 74(3), 569–592, [DOI](https://doi.org/10.1111/j.1467-9868.2011.01018.x), [paper](https://matsen.fhcrc.org/papers/evans2012phylogenetic.pdf), §2. Their path-metric problem is defined by a coupling infimum and the rooted-subtree mass-imbalance formula follows by duality. Here the finite rational case is certified constructively by a specific computed coupling attaining all cut bounds, on the project's existing carriers. No novelty is claimed for the abstract tree identity.

## Implementation and build evidence

Six isolated candidate modules: `C68Transport`, `C68GreedyGeometry`, `C68Selector`, `C68Drain`, `C68Matcher`, `C68Optimal`. Lean version, SHA-256 values, registered dependency build, isolated replay and boundary-probe status are recorded in `build.log`, public axiom probes in `axioms.log`. No `Nat`, `Int`, `Fin`, `Rat`, Mathlib, classical choice, `native_decide`, `sorry`, or raised evaluator budgets in these modules. The registered dependency build completed 82 jobs; six isolated modules and the three scratch examples pass without warnings. All 76 public probes use at most propext and Quot.sound. Initial axiom checking detected implicit classical fallback for list membership; the final proofs instead reflect the existing native Boolean membership tests. An intervening unrelated CL-13a acceptance event was reconciled with no source or baseline change, and the isolated replay passed again. No full-project build or host acceptance is asserted.

## Result and remaining obligations

Candidate ready for independent review, not integrated. No new required sub-obligation. The theorem is exact for all finite rational input coefficients with native support witnesses. A transport realization on the completed carrier, a weighted-tree extension, optimal running time, and uniqueness of the optimum are not claimed.

## Integration and paper placement

Consider integrating adjacent to the finite barycentric metric after review, leaving the completed flow comparison logically separate. Catalogue as P80 constructive transport attainment plus universal finite rational lower bound. No production file or catalogue projection was edited.

