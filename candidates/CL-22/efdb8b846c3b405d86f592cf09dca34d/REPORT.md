# CL-22 — Completed child and back operators on the named Ω carrier

## Statement and scope

P19, native Lean 4.35.0. Claim `efdb8b846c3b405d86f592cf09dca34d`; reservation `00963224d5ce48ddbb91a0f8d054daeacf7a17e9` adds only a Dot event to exact source `28261f061b249eaa2b1728665ba8ebc67f12d1b9`. Historical baseline SHA-256 `1f07bac1271dc8b8d89ec06f64ef4cb362338f1987fd314c8e98ad4db4273fe9`.

For each base point and each native label `c : TreeN`, define the child map `S_c` and back map `T_c` on the existing `OmegaHaarNamedEnergyCompletion`, over `TreeR QStar`. The two lifts agree with the actual finite child sum and back sum (no duplicate-free hypothesis on their input representations). On global edge coordinates,
```text
(S_c X)[e] = X[parent(e)] if label(e)=c, otherwise 0
(T_c X)[e] = X[child_c(e)]
T_c S_c = I, and T_c S_d = 0 for c ≠ d.
```
They are linear, nonexpansive in squared energy distance, and mutually adjoint with respect to the actual energy pairing. The child map is isometric. For a finite duplicate-free label list L, the sum of child/back composites is the self-adjoint idempotent coordinate mask on L. Its energy is the sum of the energies of the back channels, with a separate nonnegative residual in the full carrier. No finite list acts as identity on the full carrier; an omitted-edge unit witnesses the defect. On the explicitly defined subspace supported on edges whose entire backward label history is in L, the finite sum is the identity; that subspace is invariant under allowed child maps and back maps. On this native carrier (axis label zero), the history-restricted subspace has a nonzero state exactly when L contains zero. No classical C*-classification is asserted.

## Reuse and dependencies

- `Phase3_0135.EdgeBranching`: `p3em_parent_child`, `p3em_child_parent`. These give partial-inverse edge maps; parent is not globally injective, only injective on the same-label slice.
- `Phase3_0135.BranchingBalance` and `Phase3_0136.BranchingAdjoint`: `p3enFiniteChildSum`, `p3eoFiniteBack`, `p3eo_child_sum_on`, `p3eo_child_sum_off`; `Phase3_0137.BranchingResolution`: `p3ep_finite_back_coord`. Exact agreement on these actual finite formulas is checked, not assumed.
- `G336ExplicitEdgeExhaustion`, `G332NestedRealStrongIntegration`, `G0j56EdgeGradientFamilyClosure`: use the existing finite-stage edge integrals and their eventual individual coordinate equality to integrate arbitrary prescribed edge data pointwise, then separately prove global finite energy and construct the explicit truncation data. No new standalone ℓ² carrier, completeness postulate or scalar selection principle.
- `G545HaarNamedLimitTruncation`, `G546HaarTrackedEnergyCompletion`, `G544HaarTruncationSequentialDensity`: use the input's named finite cuts and edge names, the existing explicit reconstruction `omegaHaarTruncationNamedSequence`, and `omegaHaarNamedEnergyEquivalent_iff_limit` to descend to the quotient. `Phase3_0053.FiniteDensity.p3bc_named_density` supplies the exact source approximation rate.
- `G550HaarCompletionBilinearEnergy` and `G593HaarFiniteEdgeProjection`: energy as a least upper bound of all finite probes, pairing as finite cross-sum limit/polarization, and separating coordinates. Searched the repository for uses of the actual finite maps; the native finite and coordinate endpoints existed, not the completed operators. CL-24 already covers the larger Toeplitz/Cuntz, transport-grading and Kirchhoff programme.

## Derivation and countercheck

For a target finite probe list, first retain only the active labels of the partial edge map, then read the surviving source edges. The partial inverse proves that this list is duplicate-free whenever the original probe list is. Sums of edge squares on the target probe equal exactly the corresponding source sums. The same calculation with an exterior mask transports every certified source tail cutoff to an explicit target cutoff without worsening its error, using the opposite partial bijection to move the cut. Inactive coordinates have zero cost. Edge names on the target cut are inherited from the matched source edges. Integrating the new edge data in the same pinned gauge and applying the existing native named reconstruction gives an actual map on the original quotient. Equal input classes have equal pinned limits and consequently equal output classes. The lift also commutes with the existing change of pinned base point, since that change fixes the edge coordinates.

Taking least upper bounds yields nonexpansiveness. The back-after-child identity plus nonexpansiveness in both directions gives exact child isometry. Polarization yields exact pair preservation. Edge products between a retained-label state and a complementary-label state are zero at every finite probe, so their limiting pairing is zero. This proves adjointness using the back/child mask as well as the finite-list energy decomposition. For a named input at precision k, applying either operator to its canonical finite projection differs from applying it to the full input by squared energy at most `ofQ (eps (succ (k+k)))`. The inherited numeric rate is not a uniform finite cutoff independent of the named input.

The identities compare only actual edge states on the same completed response carrier. A finite list omits the successor of its maximum label, giving an explicit edge unit omitted by the mask for every such list. Checking only the current label is not sufficient for invariant restriction under back: the completed restricted carrier therefore records every ancestor label. Its algebraic invariance and identity are checked without assuming that arbitrary fixed-label domains remain invariant. Every actual edge eventually has a zero-labelled ancestor. Conversely the unit of a zero-labelled spine edge stays on the zero-labelled ancestral chain, and is a nonzero witness whenever zero is allowed.

## Primary sources

Joachim Cuntz, *Simple C*-algebras generated by isometries*, Commun. Math. Phys. **57** (1977), 173–185, [publisher](https://link.springer.com/article/10.1007/BF01625776), DOI [10.1007/BF01625776](https://doi.org/10.1007/BF01625776). The publisher's primary abstract was checked: the finite family acts on a complex Hilbert space and satisfies the sum-of-range-projections identity before the simplicity conclusion. The full article PDF was unavailable through the publisher and Project Euclid in this run. Our native construction proves the operators and a scope-dependent finite identity, and in fact disproves that identity on the full Ω edge carrier. It asserts no universal norm closure, simplicity or originality relative to known isometry theory.

## Implementation and build evidence

One isolated module, `CompletedBranching.lean`. Representative independence: `cl22_named_respects`, `cl22_lift_pinned`. Quantitative control: `cl22_move_exterior_on`, `cl22_sqDist_le`, `cl22_named_truncation_error`. Exact completed geometry: `cl22_child_coord`, `cl22_back_coord`, `cl22_adjoint`, `cl22_child_energy`, `cl22_resolve_coord`, `cl22_resolve_energy_split`, `cl22_finite_labels_strict`, `cl22_history_resolution`. See `dependencies.log`, `build.log`, `axioms.log` and `validation.txt` for actual commands, exit codes, exact source and proof probe coverage. The targeted build completed 989 dependency jobs. The final candidate compiled without diagnostics; 57 public and 13 private declarations use only propext and Quot.sound. Preliminary checks exposed deprecated conditional lemmas and the convention for the off-diagonal indicator; these were corrected before the final build. No Mathlib, new registered modules, or default project build.

## Result and remaining obligations

The native completion lift and modulus, quotient independence, adjoints, and norm/coordinate resolution are addressed on the actual named carrier. CL-24 remains separate for the wider operator-algebraic, grading, and harmonic/Kirchhoff compatibility claims. In particular neither an Ω Hamiltonian nor a physically selective detector dynamics follows. No new blocking child is needed for the exact CL-22 scope.

## Integration and paper placement

Register only after independent verification and acceptance, e.g. as `Phase3_0137.CompletedBranching`. Add exact source and endpoint evidence to a native-only P19 record; keep classical operator/norm-closure statements separate. Appropriate mathematical anchors for Papers A and C; no physical interpretation or manuscript release claimed here.
