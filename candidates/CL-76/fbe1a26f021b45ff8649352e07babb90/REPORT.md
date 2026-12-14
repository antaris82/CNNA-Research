# CL-76 / P95: Exact optimal uniform adaptive cut

## Statement and scope

On the actual native root data type OmegaCylinderDatum b [], put q = IndexPort.count b ≥ 2. A budget s counts internal split nodes, not leaves. Write s = (1 + q + ... + q^(h−1)) + r with 0 ≤ r < q^h (empty sum at h=0). Then the minimum of the evaluated native collision over all cuts of budget s is
q^(−h) − r (q−1) q^(−2h−1).
An explicit cut obtains the minimum by a complete depth-h tree followed by r further depth-h splits. It also maximizes the existing native scaled Green gain. If the squared error of a classical Hilbert–Schmidt Green realization is q/(q−1)^2 times the native collision at each cut, the same finite cut minimizes that squared error, with the corresponding scaled exact value. This last assertion is conditional, not a construction of the operator.

Claim base c925d5cd540bd8bd534234390393468b26b4bd34; validation checkout 4132a7e578b19ff8ff07544dd2e4678664292be5 (claim event only). Lean 4.35.0. The constructor and budget-band existence are constructive; the evaluated-order proof lives in the classical comparison bridge, not in the native production import graph.

## Reuse and dependencies

P95 in knowledge/reports/SPECTRAL_NETWORK_REVIEW.md proposes the optimum analytically and anchors the actual cylinder datum and Green gain. Reused LocalStar.Rootless.OmegaCylinderDatum (b : TreeN) : Word (Child b) → Type (G359ProjectiveCylinderPairing), its actual full-child split, omegaSectorCylinderWeight_step (G370SectorCylinderCauchy), p3crCellSquare and p3crAdaptiveCollision (Phase3_0094.AdaptiveGreenBudget), and p3cv_green_root_information (Phase3_0098.GreenInformation). Bridge.FiniteIndexPort supplies the exact count and Child/Fin correspondence; Bridge.RealEvaluation supplies rationalValue. The candidate transports FinSum.sumC, cylinder masses and collision to real evaluation by induction, then transfers the inequality to actual evaluated scaled gain. Source/catalogue and changelist search found the collision/gain identities and the analytic proposal, not an exact optimality endpoint. The general actual Green realization remains separate (related CL-84 and its existing actual-carrier follow-up).

## Derivation and countercheck

Mass is conserved at a split because every child's mass is the parent's divided by q. Thus the sum of leaf masses is one (the equality case of Kraft), and the number of leaves is 1+(q−1)s. Set a=q^(−h) and c=q^(−h−1). Every leaf mass x=q^(−d) lies outside the open interval (c,a), so (x−a)(x−c)≥0. Summing this polynomial yields the affine lower bound C≥a+c−ac L for collision C and leaf count L. This avoids an unproved greedy exchange premise and yields equality when all masses are a or c. The explicit witness distributes r among q child blocks with capacity q^(h−1) per block using min(capacity, remaining budget); its allocation sums exactly to r, and all leaf depths are h or h+1. The proof covers s=0 and incomplete final levels, and works with arbitrary atom payloads for all competing cuts. Substituting L=q^h+(q−1)r gives the stated closed form. The actual native gain is q(1−C); multiplying by q>0 reverses the order as required. The conditional HS multiplier is positive.

Independently, exact rational recursion enumerated distinct attainable collisions for 52 arity/budget pairs (2≤q≤5, 0≤s≤12), testing all 5,642 values. It verified that the formula occurs and no attainable collision is smaller. This finite check is not the universal proof. The argument relies on uniformly spaced q-adic masses; it does not apply to an arbitrary unequal child mass distribution or to an individual state error.

## Primary sources

Leon Gordon Kraft, “A device for quantizing, grouping, and coding amplitude-modulated pulses,” MIT M.S. thesis, 1949, https://hdl.handle.net/1721.1/12390. MIT's original catalogue entry was checked; the PDF download was inaccessible in this run, so no page-level claim is made. Its coding context motivates the mass identity; the exact equality used here is proved on the native full datum rather than imported as an external theorem. The primary CNNA source declarations and P95 report listed above were used for the Green comparison. The classical exact Hilbert–Schmidt multiplier is an explicit hypothesis, not a literature-derived conclusion or a priority claim.

## Implementation and build evidence

AdaptiveOptimum.lean, with endpoints leaf_budget, kraft, affine_lower, balanced_optimal, native_collision, budget_band_optimum, green_gain_max and conditional_hs_optimal. See raw axioms.log and build.log for commands, pinned versions, exits and the 14 probes. Early iterations exposed name resolution and rewriting errors, fixed in the final replay; no full-project build or host acceptance is asserted. exact_control.py is independent exact arithmetic evidence.

## Result and remaining obligations

Candidate solves the full uniform fixed-split problem and the stated conditional transfer. No new required sub-obligation was identified: the unconditional classical operator realization is not claimed and the relevant carrier bridge is already tracked. An arbitrary state-error or nonuniform analogue is outside the task. Independent review precedes integration.

## Integration and paper placement

Register as an isolated Mathlib comparison on the CNNA native datum; do not pull Mathlib into the native graph. Cross-reference P95's adaptive spectral/Green discussion and record the precise multiplier hypothesis. Any future integration must record the exact released source commit and host evidence, without upgrading the conditional comparison to an unconditional operator result.
