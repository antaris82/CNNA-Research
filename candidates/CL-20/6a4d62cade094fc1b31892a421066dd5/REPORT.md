# CL-20 / P18: Orthogonal cuts obstruct sector independence

## Statement and scope

For a compatible complex Hilbert realization of the native named Ω energy carrier and a disjoint pair of real cuts, their represented re-minimizations P and Q are nonzero orthogonal star projections. For von Neumann algebras R and S with P in R and Q in S, there is no intermediate factor R ⊆ N ⊆ S′. In particular there is no intermediate type I factor. The sharp vector states at P and Q have no product extension. More strongly, no normalized positive linear functional on a joint unital star algebra containing the represented P and Q can take value 1 on both.

Compatibility here requires the actual native pairing after real evaluation, zero preservation, dense complex linear span, and intertwining of both native cut re-minimizations with bounded operators. It does not assert existence of a faithful complex realization of the full native algebra. This is not a claim about spacetime locality, separated QFT regions, or detector outcomes.

## Reuse and dependencies

The native witness uses p3cxEtaAt, p3cx_eta_at_fixed and p3cx_eta_at_root_unit from the native cylinder normal form. The explicit binary cut and its outside child of index 2 use p3sh_unadmitted_disjoint. The zero composition uses omegaHaarCompletion_reminimize_disjoint_zero and representation on a dense linear span; Bridge.RealEvaluation evaluates the native pairing. Mathlib supplies the invariant-subspace characterization VonNeumannAlgebra.IsStarProjection.mem_iff. ProblemReview01 and ProblemReview02 already record the analytical obstructions; the deliverable here is their formalization with an explicit compatibility interface.

## Derivation and countercheck

Native unit vectors fixed by the cuts survive the pairing-preserving map as represented unit vectors. Idempotence, self-adjointness, and zero product follow by testing on the embedded dense generators. If N were an intermediate factor then P belongs to N and Q commutes with N. The orthogonal projection E onto the closed complex span of aPx for a in N lies in N and its commutant by invariance under both. Hence E is scalar. EP=P forces this scalar to be nonzero, but QE=0 then forces Q=0. For the state conclusion, 1−(P+Q) is a star projection, while simultaneous sharpness would give it expectation −1. The exact matrix control distinguishes the scalar center of a matrix factor from the diagonal algebra, where orthogonal nonzero projections coexist without contradicting the theorem.

## Primary sources

C. J. Fewster, The split property for quantum field theories in flat and curved spacetimes, arXiv:1601.06936, Introduction, equations (2)–(5), https://arxiv.org/abs/1601.06936. Its split inclusion and product-state formulation are comparison context only; these Ω cuts are not identified with a spacetime net.

## Implementation and build evidence

SectorIndependence.lean replays in Lean 4.35.0 against the pinned source with no warnings. Eleven endpoint axiom probes report only propext, Quot.sound and, for the Hilbert comparison, Classical.choice. Targeted dependencies and replay are recorded in build.log and axioms.log. exact_control.py gives 625 exact finite checks and is supplementary to the Lean proof. No full build or production integration was run.

## Result and remaining obligations

The negative result holds for the stated compatible realization. Existence of the full von Neumann algebra realization is separate and already tracked in CL-23; this candidate adds no duplicate obligation. It does not prove a general split-property failure for unrelated representations or a physical sector-selection law.

## Integration and paper placement

This isolated candidate belongs on the classical comparison side, under CONTINUUM_RESEARCH/MATHLIB_BRIDGE, not in the native build path. P18 can cite the native disjointness and the conditional classical obstruction separately after independent verification and integration.
