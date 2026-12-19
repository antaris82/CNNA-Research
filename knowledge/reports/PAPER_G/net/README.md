# Paper G · Reconstructing the cone order and edge separation

Unsealed native research draft for adoption. Base `787a63622f4aa3d77fc100022eed3864adac1792`. All results concern arbitrary base point p and arbitrary Haar anchors a,d on the named Ω energy completion. The algebras are the actual unital real response quotients on this one carrier. Arity is b+2, so b=0 denotes binary.

## What the proof adds

Write A(a) for the subset of R181ResponseAlgebra p defined by r185RegionAlgebra p (r185ConeRegion a), and P(a) for the sector class. In the following, commutation means every element on either side commutes with every element on the other.

* **Order.** P(a) belongs to A(d) exactly when a ≤ d. Equivalently A(a) ⊆ A(d). Equality of the two subalgebras recovers the anchor itself. A regional element acts as one scalar on the exterior. The incoming edge at a common upper bound is a unit vector annihilated by both sector projections. Testing P(a) on it forces the exterior scalar to vanish, so the existing exterior-kill test gives a ≤ d.
* **Commutation.** A(a) and A(d) commute exactly when the cones are edge-disjoint or both binary. A cone is abelian exactly in the binary case. For nested cones with nonbinary outer cone, take the binary anchor at the inner root and an anchor of outer arity one step below that root. These two generators cross, even though the two parent projections commute. In particular commutation alone cannot recover edge separation.
* **Separation.** The cones are edge-disjoint exactly when their algebras commute and neither is contained in the other. Independently, they are edge-disjoint exactly when the intersection is the scalar multiples of their common unit. The common exterior test identifies the two scalars, and the projection plus its residual exhausts every vector. Overlap gives a shared nonscalar binary sector at the source of a shared edge.

## Dependencies and limits

G705 supplies the regional algebra, isotony and disjoint locality (P01). G706 supplies omitted-edge vectors. Phase3_0099.RegionalScalar gives one scalar on the exterior, Phase3_0102.FixedArityDynamics gives fixed-arity commutation, Phase3_0118.RegionalAccess supplies the anchor order test and crossing criterion. The proof uses the R251 sector cases and R252C projector injectivity and auxiliary disjoint sector. CL-96 concerns read decoders. CL-20 concerns product extension and split obstructions. A scalar intersection does not establish a tensor product or statistical independence. There is no identification here of an edge relation with spacelike separation, nor a closure or continuum theorem. No hypothesis of an ambient physical spacetime is used.

The isolated test used Lean 4.35.0 with the existing native .olean cache. A static scan resolved direct and transitive project imports using the base lakefile, compared all 971 source files byte for byte with the cache checkout, and checked that the corresponding compiled files exist. The dependencies were not freshly rebuilt. See ConeNet.log for the two checkout IDs, file digest, commands, and axiom output. For replay, build only the three imported native modules and their dependencies in the intended environment, compile ConeNetDraft.lean and probe the 19 declarations in LocalStar.Rootless. This does not constitute a sealed submission, independent verification or publication clearance.
