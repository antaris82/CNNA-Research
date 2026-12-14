# Paper E — intrinsic oscillator network, common clock and slow relative phase

Owner-directed research, 2026-12-14. Source snapshot 8c3380fa58dc90d3eab935fa1b3420da88d23e63. Staging area for unsealed formalization drafts, not an author claim or kernel-approved candidate. The original owner request is to test intrinsic neighboring oscillator interaction and subtle relative time differences without imposing physical units. All times and energies in this report are normalized mathematical quantities. There is no Planck-scale identification, universal physical clock, or emergent exclusive event claim.

## EW-O1 (CL-93) — Actual sibling coupling without a supplied constant

Write P for the scalar sibling arity r249P, M=P-1, and let Q be the actual base cut, A_i the actual adjacent descendant cuts, and e_i the existing unit visible sibling evaluation modes. In the native carrier C_i=Q A_i Q. The existing ff_mc_sibling_compressed and ff_foil_adjacent_native_lambda give, for e_j in ran Q,

$$C_i e_i=\lambda e_i,\quad C_i e_j=\lambda g e_i\quad(i\ne j),\quad
g=\langle e_i,e_j\rangle=-1/M,\quad\lambda=M/P^3.$$

Hence the actual off-diagonal compression coefficient is exactly -1/P^3. This is a compressed response coefficient, not yet a continuous Hamiltonian coupling constant. The compressed maps for i and j give an exact order-sensitive read on e_j:

$$\langle e_i,(C_iC_j-C_jC_i)e_j\rangle=\lambda^2g(1-g^2).$$

Derivation: the first ordered result is lambda^2 g e_i and the second is lambda^2 g^2 e_j. In the rational realization the displayed read is nonzero for P>2, with P=2 an essential negative control (the two visible directions are collinear and the compressed maps agree there). Sibling descendant projections can be disjoint even though their compressed maps do not commute. Do not equate this with noncommutativity of the disjoint descendant cuts themselves.

Stronger actual native generator identity. Put K_i=[Q,A_i] and d_i=K_i e_i. O4GlobalClock proves the global rank-two representation K_i x=<e_i,x>d_i-<d_i,x>e_i, and Qd_i=0. Since all e_j are Q-fixed, it follows that

$$K_i e_j=g d_i,\qquad E(K_i e_j)=g^2 \lambda(1-\lambda)\quad(i\ne j).$$

Thus an adjacent response generator does act on a different sibling visible mode; its exact strength follows from the actual Gram overlap and actual commutator scale, not a freely chosen coupling. This does not imply a prescribed sum of generators is the actual global dynamics. For disjoint cuts, d_i=lambda e_i-A_i e_i, and expansion using Q A_i e_i=lambda e_i, self-adjointness, A_i A_j=0 yields

$$\langle d_i,d_j\rangle=-\lambda^2 g,\quad
\langle d_i/\sqrt{\lambda(1-\lambda)},d_j/\sqrt{\lambda(1-\lambda)}\rangle
=-\frac{\lambda}{1-\lambda}g.$$

The dark Gram formula is an analytically derived target, not a new Lean endpoint in the attached draft. With d_ij=<d_i,d_j>, the actual generator bracket on e_j is
$$[K_i,K_j]e_j=-d_{ij} e_i+g d_{ij} e_j.$$
Check the convention of the native bracket before stating this endpoint. For P>2 this is nonzero: its pairing with e_i is -d_ij(1-g^2). Prove the exact disjointness and dark Gram from actual cuts; a free choice of dark overlap is not permitted. Extend to three distinct siblings by the native Gram matrix and then the finite list, and test cross-level shared modes using the already actual p3bq_depth_lie (not an assumption of adjacency in Euclidean space).

The existing ff_mc_sibling_compression_row already gives on r selected sibling coefficients the matrix
$$P^{-2}I_r-P^{-3}{\bf1}{\bf1}^{T}.$$
Its collective eigenvalue is (P-r)/P^3 and contrast eigenvalue 1/P^2. The existing collective/contrast eigen theorems are reused, not claimed as new. For r=1 the contrast subspace is zero; for r=P the equal-coefficient chart is the zero vector, not a zero-frequency nonzero oscillator; P=2 requires this boundary care. Coefficient space is not automatically an orthonormal physical coordinate space. The sibling Gram is (P I-11^T)/(P-1) and the spectrum of the compression in the actual chart needs that binding. CL-57 covers simultaneous orthogonal planes and torus density at fixed geometry; reuse it for those exact questions, do not duplicate or assume its open endpoints.

Draft SiblingCouplingDraft.lean packages the exact compressed cross coefficient/order reads and actual generator cross/energy. The nonzero order corollary, dark Gram/bracket, and arbitrary-list actual generator extension are remaining native targets. All new code is unbuilt; existing source proofs were inspected.

## EW-O2 (CL-94) — One reference clock, not one independently rescaled clock per oscillator

For the existing adjacent-foil flow, the doubled response has angle -4a_n, a_n=adjacentHalfAngle n, and chord c_n>0. The proved source limits are (n+2)a_n->1 and (n+2)c_n->4. Choose one reference sequence of step counts N_n(t)=floor(t/c_n) (t>=0). Then N_n(t)c_n->t from the actual clock bracket. For a second foil family m(n) tending to infinity with (n+2)/(m(n)+2)->omega, the same count gives

$$\frac{4a_{m(n)}}{c_n}
=\frac{4(m(n)+2)a_{m(n)}}{(n+2)c_n}\frac{n+2}{m(n)+2}\to\omega,\quad
-4N_n(t)a_{m(n)}\to-\omega t.$$

Thus the actual chart read of the second foil has the compatible oscillator limit X(z,omega t) under a common tick convention, while the reference limit is X(z,t). The relative phase for equal initial phase is (1-omega)t in the sign convention of the source. If m=n+1, omega=1; if m=2n+2, omega=1/2. Independent time rescalings would hide this comparison. Nothing in this theorem derives a shared microscopic update schedule for the two foils. The two actual read families are compared via their existing transports; they are not proved independent physical subsystems or a coupled joint flow on one carrier. Prove these two ratio examples and the actual read limit in the classical bridge, using the existing scalar realization. A different relative phase is not a Lorentz transformation or relative spatial motion. No physical unit is imposed.

Draft CommonReferenceClockDraft.lean contains the general ratio and actual-read convergence; the two explicit reindexing examples and joint realization are separate remaining endpoints. Its hypotheses on reindexing and common tick count are explicit. Do not claim a new autonomous evolution from a comparison of two separate families.

## EW-O3 (CL-95) — Slow relative phase of actual collective/contrast sibling modes

This is a distinct scaling question from CL-57's fixed-geometry density. For fixed r>=2 and P>r, the existing sibling spectrum supplies the collective and contrast parameters l_c=(P-r)/P^3 and l_k=1/P^2. For the actual two-sibling word [a,b,q], the source ff_r249_sibling_defect_plane gives, on its normalized visible/residual plane with eigenvalue l in (0,1), the rotation matrix

$$\begin{pmatrix}1-2l&-2\sqrt{l(1-l)}\\2\sqrt{l(1-l)}&1-2l\end{pmatrix}.$$

This is the single sibling-word convention (angle +2 arcsin sqrt(l)), distinct from the doubled adjacent response of EW-O2 (angle -4 arcsin sqrt(l)). Generalization to a duplicate-free r-list requires the actual summed cut to be a projection and a word realizing its reflection, with appropriate nonzero modes. The r=2 analytic result therefore has a concrete same-word route via existing ternary/quaternary shared rotation and its general-arity pair extension; the general r-list result is a conditional spectral scaling until that route is bound. For fixed r, define

$$u=1/P,\quad v=\sqrt{1-r/P}/P,\quad \delta_P=2(\arcsin u-\arcsin v).$$

Rationalization gives the exact identity
$$P^2(u-v)=\frac{r}{1+\sqrt{1-r/P}}\longrightarrow r/2.$$
Both arguments tend to zero. The mean-value theorem, or strict differentiability of arcsin at 0, gives (arcsin u-arcsin v)/(u-v)->1. Therefore

$$P\delta_P\to0,\qquad P^2\delta_P\to r.$$

This is a genuine two-scale result: for N_P(t)=floor(t P^2), N_P(t)delta_P -> r t at fixed t>=0, whereas floor(t P)delta_P ->0. For r=2, the relative phase tends to 2t on the slower scale. Individual unwrapped phases on the P^2 scale diverge; do not claim a limit of the individual oscillators on that scale. The relative multiplier exp(i N_P delta_P) converges after consistent identification of the two rotation orientations (a common reference/read is needed to interpret it); an actual limit of local interference observations remains to be constructed. If the sibling word is doubled, all these phase differences are doubled; no factor of two is silently absorbed.

For r(P)/P -> rho in (0,1) and valid nonzero collective/contrast directions, P delta_P -> 2(1-sqrt(1-rho)), so a nonzero leading difference is possible on the original scale for growing neighborhoods. For r=P the collective chart vanishes, and one must not interpret the formal eigenvalue as an oscillator. The growing-neighborhood extension and floor-clock relative multiplier are mathematical targets, not already kernel-checked code. The source arity and the chosen observation scale are distinct, and the physical significance of the slow scale is not asserted.

Draft SiblingBeatDraft.lean contains the exact root identity, root limits, strict-derivative divided slope, and two angular limits for P=n+r+2. The source binding is via ff_mc_sibling_collective_eigen, ff_mc_sibling_contrast_eigen, ff_r249_sibling_defect_plane and ff_r249_ternary_quaternary_shared_rotation. The fixed r>=2 theorem analytically uses no external free parameter besides the number of selected siblings. Mathlib API documentation checked: Real.hasStrictDerivAt_arcsin, HasStrictDerivAt and hasDerivAtFilter_iff_tendsto in Analysis.SpecialFunctions.Trigonometric.InverseDeriv and Analysis.Calculus.Deriv.Basic (current public docs 2026-12-14; exact project version must be checked at host). A first-derivative limit of arcsin(x)/x alone is not sufficient to bound the subleading moving-pair difference; strict differentiability is the load-bearing argument.

## Network, sensitivity and DRP stop conditions

This gives a concrete link E-W1/W2/W4/W7/W9: derive a Gram-coupled finite oscillator family from actual visible and dark vectors, then study its joint fixed word. The three-sibling case is the first nontrivial test of independent contrast modes. Reuse CoupledDepthLie for cross-level brackets. Do not construct an arbitrary sum, choose a switching schedule based on the desired winner, assume a tensor product or insert a coupling g. First prove the actual word and its invariant span and exact energy ledger. A common time scaling must preserve the relative phases relevant to the actual regional read; compare same-energy opposite-phase preparations as in CL-92. For identical uncoupled oscillators the relative phase is constant, not asymptotic synchronization. The conservative fixed word acts isometrically on global states, so for the same word W, ||W x-W y||=||x-y||, by repeated reflection pair preservation. Any bounded linear regional read is at most Lipschitz in the global difference; thus arbitrarily small initial global state differences cannot become a fixed positive state separation under such a word even on very long horizons. Relative phase accumulation caused by different operators/frequencies is a different mechanism, not state amplification by the same isometry. Exact label thresholds may be discontinuous, but a robust persistent record with a fixed positive margin requires actual amplification/readout/feedback or a different hypothesis. Test common-mode symmetry, ties, finite margins, phase noise, dark preparation, first-hit existence and persistence. Derive conditional feedback and shared resource activation or a precise obstruction; do not assign a physical clock or fit an event threshold to Born weights. The previous residual count construction CL-91 supplies a conditional timing/count comparison; its physical complement invariant and root activation remain independent open questions.

The decisive next step after these formalizations is a native finite three-oscillator common-word example, with explicit Gram blocks, remote-phase-to-local-read witness and comparison of actual first eligible hit times if possible. No stochastic or physical DRP claim is made. Literature check: these are algebraic compression and elementary real-calculus consequences of the project sources, not a novelty assertion about normal modes, beats or oscillator synchronization; classical comparison uses the named Mathlib definitions. No external physical assumptions or units are needed.

## Executed independent comparison

The Python Fraction loop over P=2..64 and r=1..P checked 2079 exact algebraic coefficient cases, including all full-list formal zero eigenvalues and the P=2 order-read counterexample. It verifies scalar formulas, not native projection/embedding realization. High precision mpmath (70 decimal digits), r=2, gave the printed values in comparison_results.txt. These were executed in the assistant's container; comparison.py transcribes the operations. Finite tests do not establish limits; the proof above does. No native or Mathlib Lean compilation, axiom replay, physical simulation, or owner comparison host run was performed. In particular the unbuilt comparison drafts may need adjustments for the pinned Mathlib API. The new CL tasks are intended for eligible authors and independent reviewers under the actual current workflow. Existing reserved claims and releases are untouched.

## Source reuse at exact snapshot

- [PHASE_III/Phase3_0202/FoilMultiChannelSpectrum.lean](https://github.com/antaris82/CNNA-Research/blob/8c3380fa58dc90d3eab935fa1b3420da88d23e63/PHASE_III/Phase3_0202/FoilMultiChannelSpectrum.lean) — Git blob `9ed32f356972c741ad13439ec6b3acd82874a163`
- [PHASE_III/Phase3_0201/FoilR249SiblingRotations.lean](https://github.com/antaris82/CNNA-Research/blob/8c3380fa58dc90d3eab935fa1b3420da88d23e63/PHASE_III/Phase3_0201/FoilR249SiblingRotations.lean) — Git blob `4b4261ae0fa9b36f5de2d69ee31f58ea2af0c0b7`
- [PHASE_III/Phase3_0201/FoilO4GlobalClock.lean](https://github.com/antaris82/CNNA-Research/blob/8c3380fa58dc90d3eab935fa1b3420da88d23e63/PHASE_III/Phase3_0201/FoilO4GlobalClock.lean) — Git blob `14992ded29985ef792b360af797c139ebc6467bc`
- [PHASE_III/Phase3_0199/GenesisFoilAdjacentTransport.lean](https://github.com/antaris82/CNNA-Research/blob/8c3380fa58dc90d3eab935fa1b3420da88d23e63/PHASE_III/Phase3_0199/GenesisFoilAdjacentTransport.lean) — Git blob `3fb2947ffcaaddcd121415b070a7bd834d1e1508`
- [PHASE_III/Phase3_0201/FoilR249RotationPowers.lean](https://github.com/antaris82/CNNA-Research/blob/8c3380fa58dc90d3eab935fa1b3420da88d23e63/PHASE_III/Phase3_0201/FoilR249RotationPowers.lean) — Git blob `37cb546fafc548d1f75e730f83430134fa8f2014`
- [PHASE_III/Phase3_0200/FoilNativeFlow.lean](https://github.com/antaris82/CNNA-Research/blob/8c3380fa58dc90d3eab935fa1b3420da88d23e63/PHASE_III/Phase3_0200/FoilNativeFlow.lean) — Git blob `ee49d53429454fdf67cd5aa90d1344b7795499b0`
- [PHASE_III/Phase3_0067/CoupledDepthLie.lean](https://github.com/antaris82/CNNA-Research/blob/8c3380fa58dc90d3eab935fa1b3420da88d23e63/PHASE_III/Phase3_0067/CoupledDepthLie.lean) — Git blob `85ec3bcd1158fd1ebe6ab929cef42a856a8c343f`
- [PHASE_III/Phase3_0203/FoilSiblingChartEnergy.lean](https://github.com/antaris82/CNNA-Research/blob/8c3380fa58dc90d3eab935fa1b3420da88d23e63/PHASE_III/Phase3_0203/FoilSiblingChartEnergy.lean) — Git blob `f9ead6a038a572c388640ffced82f7c6430b4e7a`
- [CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilChordClock.lean](https://github.com/antaris82/CNNA-Research/blob/8c3380fa58dc90d3eab935fa1b3420da88d23e63/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilChordClock.lean) — Git blob `9cdc216068ae9c21ebca5fa2f0fe63b6cf79f77a`
- [CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilClassicalFlow.lean](https://github.com/antaris82/CNNA-Research/blob/8c3380fa58dc90d3eab935fa1b3420da88d23e63/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilClassicalFlow.lean) — Git blob `8d49547c278663803dd8296c6dce693323b00cc4`
- [CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilSemiclassicalOscillator.lean](https://github.com/antaris82/CNNA-Research/blob/8c3380fa58dc90d3eab935fa1b3420da88d23e63/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilSemiclassicalOscillator.lean) — Git blob `2c9240d1a62282ddc47520bff1bc673cc6071ae0`
