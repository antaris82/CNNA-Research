# CL-32 / P28: four-point necessity for the primitive tree

## Statement and scope

For four arbitrary addresses in an actual native child-word tree, the largest two of the three opposite-pair sums of the primitive path metric coincide. The same holds for any common nonnegative rescaling, and for limits of the three sums along any nontrivial filter, including pointwise limits of six pair distances on a four-point test set. At each stage the arity, addresses and common scale may vary. Every such metric is separated from the integrated effective A01 quartet by at least 2048/305 in uniform pair-distance error. This is a lower bound, not an assertion that a primitive metric attains it. Claim 1cf515f93d4547e887741c8083d8e4eb; claim base c3fd1c85ebafdc2235a62b21e8bca60f71e7c996.

## Reuse and dependencies

LocalStar.AlgebraicTreeDistance supplies PrefixPartial.rdist_globalR, identifying actual counted RDist Word.IsParent with native globalR. LocalStar.GlobalResistance gives globalR_depth and globalR_symm, and LocalStar.DepthGeometry gives lca_three on actual greatest shared tails. The bridge avoids a new tree/path definition and does not assume equal depths. Phase3_0211.A01FiniteWitness supplies the integrated CL-28 endpoint LocalStar.Rootless.A01.four_point_values. Its actual normalizer and numerators are transported to the three real sums; no A01 matrix, new witness inventory, or response computation is duplicated.

## Derivation and countercheck

Writing each distance as the sum of endpoint depths minus twice the shared depth reduces the four-point bound to lower bounds on sums of shared depths. For a minimal cross-pair shared depth, the triangle min inequality bounds both within-pair shared depths from below. If the opposite cross entry is at most the larger within-pair entry, the first cross sum suffices. If it is larger than both, two other triangle inequalities bound both remaining cross entries by the respective within-pair entries. Permuting gives all three inequalities. Closure uses continuity of max and closedness of ≤. In A01 the largest sum is 88064/305 and the other two are 79872/305. Each sum can change by at most twice the pairwise error, so a gap of 8192/305 cannot disappear for error below 2048/305. An independent exact Python check exhausts 79811 primitive quartets of varying depths (including repeated addresses), using symmetric differences of edge-prefix sets instead of the Lean shared-depth proof. It also checks the arithmetic budget at the threshold, without asserting metric attainability.

## Primary sources

P. Buneman, “A Note on the Metric Properties of Trees”, Journal of Combinatorial Theory B 17(1) (1974), 48–50, https://doi.org/10.1016/0095-8956(74)90047-1. University record and indexed excerpt of the original p. 48 inspected for the graphical path-distance four-point necessity; direct full scan could not be opened. No converse characterization is assumed. The formal proof here uses the actual CNNA shared-tail theorem and isolates the finite-limit and perturbation conclusions.

## Implementation and build evidence

PrimitiveFourPoint.lean; primitive_four, counted_primitive, four_scale, four_limit, primitive_limit, witness_budget, a01_values and a01_separation. The Lean comparison uses real evaluation of the existing native path metric. See build.log and axioms.log. Preliminary attempts corrected local noncomputable annotations, native numeral normalization and recursion budget in the literal A01 normalizer evaluation; the final isolated replay is clean. No full production build is asserted.

## Result and remaining obligations

Resolved as an isolated comparison candidate, pending independent review and integration. Linked mathematically to the already integrated native CL-28 witness, which is not edited or duplicated here. No new blocking child. This excludes approximation below the stated uniform-pair threshold by primitive tree metrics or their finite pointwise limits, not all effective geometries and not every possible limit of a changing bound on a different tuple.

## Integration and paper placement

Register as a comparison theorem attached to P28/CL-32, referencing P08/CL-28 and its existing integrated witness. Preserve the distinction between primitive path distance and the actual R249 effective resistance metric. This is mathematical comparison evidence only.
