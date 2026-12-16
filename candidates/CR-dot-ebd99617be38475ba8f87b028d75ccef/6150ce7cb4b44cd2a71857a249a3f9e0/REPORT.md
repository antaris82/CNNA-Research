# CL-23 follow-up — Compact ideal, commutative quotient, irreducible images

## Statement and scope

Fix a rootless anchor \(p\); let \(W=\mathrm{OmegaComplexHilbert}\) and \(A=\overline{\mathrm{omegaComplexSectorAlgebra}(p)}^{\|\cdot\|}\). The norm closure contains all compact operators on the represented \(W\). The restriction of compactness defines a norm-closed two-sided ideal of \(A\), whose underlying operator image is exactly the compact ideal of \(B(W)\). The ring quotient by this ideal is commutative. Under the scalar-commutant formulation of irreducibility, every nonzero continuous unital adjoint-preserving complex representation of \(A\) contains all compact operators on its target Hilbert space. This last assertion is the postliminal/GCR compact-image criterion; it is not a claim that the represented norm closure equals its bicommutant.

## Reuse and dependencies

The exact sealed CL-23 candidate \`750b3db12c094864b6c10e8707029dcc\` supplies the actual complex edge carrier, one rank-one projector, dense orbit, adjoint closure before norm completion and compact commutators after norm completion. The replay verifies its manifest and uses six sealed modules read-only. The main links are \`omega_complex_seed_rankOne\`, \`omega_complex_nonzero_cyclic\`, \`omega_complex_sectorAlgebra_star\` and \`omega_complex_normClosure_commutator_compact\`. No source of that attempt is rewritten.

## Derivation and countercheck

For the rank-one seed at \(v\), products \(S|v\rangle\langle v|T^*\) are rank-one operators on \(Sv,Tv\). Take operator-norm closure separately in each parameter, by continuity and dense orbit. Compact operators are then approximated without a general Banach approximation assumption: take a finite \(\varepsilon/2\)-net of the compact closure of the unit-ball image, and orthogonally project onto its span. The projection error on unit vectors is bounded by the distance to the net. An orthonormal basis of the span expands the approximant into a finite sum of rank-one maps. This also handles the zero space and zero operator; no finite-dimensional hypothesis is imposed on the ambient space.

The compact operators in \(A\) form a closed two-sided ideal by closure under addition, negation, and continuous composition on either side. Quotient multiplication commutes because the difference of two opposite products belongs to this explicitly defined ideal. The algebraic quotient theorem does not assert an isometry to a chosen normed Calkin model.

For a representation with scalar commutant, every nonzero vector is cyclic: its closed orbit and orthogonal complement are invariant under the adjoint-stable image, so the orbit projection in the commutant is scalar, and fixes the original nonzero vector. In the case where the seed projection maps to zero, every rank-one map factors through it, and continuity plus approximation kills all compacts. The image is then abelian and contained in its own commutant, so its operators are scalar. An arbitrary bounded operator commutes with those scalars and is therefore scalar too. The representation is onto in this case. If the seed survives, normalize a nonzero vector \(u\) in its image and define \(Jz=\pi(|z\rangle\langle v|)u\). Rank-one multiplication and the adjoint relation make \(J\) an isometry, and its range is closed. It intertwines the action and contains the dense orbit of \(u\), so it is onto. Any compact on the target pulls back by this isometry to a compact on the original \(W\); inclusion in \(A\) and intertwining realize it in the image. No separately assumed closedness of the representation's range is needed.

## Primary sources

R. V. Kadison, “Irreducible Operator Algebras,” PNAS 43(3), 273–276 (1957), [DOI](https://doi.org/10.1073/pnas.43.3.273), [original full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC528430/). His transitivity theorem concerns the standard irreducible setting; only the supplied dense orbit and the explicitly proved scalar-commutant-to-cyclicity step are used here. J. Glimm, “Type I C*-Algebras,” *Annals of Mathematics* 73(3), 572–612 (1961), [DOI](https://doi.org/10.2307/1970319). Bibliographic attribution and the standard Type-I/GCR interpretation are comparison context; Glimm's general classification theorem is not a Lean premise or a theorem claimed here.

## Implementation and build evidence

Replay is pinned to source \`2671866bd5814706e494c44460485877bf3a642e\` and Mathlib \`56a005855ea17e0b0958f73ec801ae140b0a1679\` with Lean 4.35.0. All candidate declarations are in the comparison layer. The targeted dependency build passed (2,462 jobs), the six required sealed parent modules and all five new isolated modules replayed on the pinned detached checkout, and all 16 public probes used at most propext, Quot.sound and Classical.choice. No warnings in the isolated replay. See build.log, axioms.log and replay.txt.

## Result and remaining obligations

The exact endpoint for representations is compact containment under the scalar-commutant condition and the explicit continuous unital adjoint-preserving maps in its signature. The standard equivalence of the scalar-commutant and invariant-subspace formulations of irreducibility for star representations, and the general equivalence of different abstract Type-I conventions, are not new formal claims; use the stated formulation when citing the Lean result. The represented quotient is proven commutative as a ring, not formally identified with a normed Calkin image. There is no physical or primitive word-realizability claim.

## Integration and paper placement

This is the classical remainder of CL-23, P13–P16. Independent review must bind this exact attempt together with the existing sealed carrier construction; do not mark either the follow-up or CL-23 closed on author evidence alone.
