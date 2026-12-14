# CL-95: Relative phase of actual sibling cut rotations

## Statement and scope

Claim 1fcb5aa780774077b5c8e3ccafc98b91, reserved base 079e20495de1027fcb263cfb599d697f68dd8450. Lean 4.35.0; the native carrier is the actual named weighted Ω-Haar energy completion. The comparison only uses its exact mapped spectrum and an oriented two-dimensional coordinate plane. A nonzero rotation plane requires positive visible energy and 0 < λ < 1. No common physical clock or phase-sensitive detector is assumed or derived.

## Reuse and dependencies

The existing sibling chart/compression, `ff_mc_sibling_collective_eigen`, `ff_mc_sibling_contrast_eigen`, `ff_mc_sibling_chart_energy`, `p3gp_sibling_disjoint`, `p3psWord`, and `ff_r249_sibling_defect_plane` are reused. `SiblingBeat.lean` exercises and repairs the mathlib API calls in the staged `SiblingBeatDraft.lean` and extends it to floors, multipliers, density scaling and double steps. CL-57 is about fixed-geometry joint density; CL-94 about an imposed common reference clock of distinct foils; neither is used as a proved hypothesis here.

## Derivation and countercheck

For duplicate-free selected siblings, disjoint projections sum to a self-adjoint idempotent. Do not equate the native reflection 2A−I with I−2A: a word of r native sibling reflections contributes the common sign (−1)^r relative to the product of the complements. At r=2 this sign is +1. It cancels in the ratio of oriented contrast to collective multipliers after any common number of steps. For a selected chart eigenvector v, the orthogonal residual x=(I−Q)Av has energy λ(1−λ) times the energy of v. In the corresponding normalized coordinates, the single-step positive orientation has cosine 1−2λ and sine 2√λ√(1−λ), up to that common sign. No individual oscillator limit is asserted at the P² step scale.

The exact evaluated eigenvalues are 1/P² and (P−r)/P³. With u=1/P and v=√(1−r/P)/P, P²(u−v)=r/(1+√(1−r/P)); strict differentiation of arcsin at 0 controls the moving divided slope. Fixed r gives Pδ→0 and P²δ→r, where δ=2(arcsin u−arcsin v). The natural floor, for t≥0, gives relative phase rt and multiplier exp(i rt). A doubled step at the same step count gives 2rt. If the selection fraction tends to ρ∈(0,1), Pδ→2(1−√(1−ρ)); this describes the scalar comparison under the existence of the stated nonzero chart directions. At full selection the equal-coefficient *actual chart* is zero, not a physical oscillator at zero frequency. The residual/plane layer does not prove a fixed local readout comparing the two phases.

`controls.py` checks the diagonal projection model to discriminate the parity signs, and exact scalar spectra with Fractions. Float convergence diagnostics are separate and do not enter the proof.

## Primary sources

For the only external analytic input, the arcsine derivative, checked NIST DLMF §4.24.7 (https://dlmf.nist.gov/4.24.E7) and the original formal implementation `Real.hasStrictDerivAt_arcsin` in the pinned Mathlib `Trigonometric/InverseDeriv.lean`. The latter uses strict differentiability, not a one-point first-order estimate blindly subtracted at two moving points. No literature novelty or priority claim.

## Implementation and build evidence

All five isolated Lean files exit 0 without warnings. The 22 endpoint axiom probes contain only the allowed native or comparison axioms. See build.log and axioms.log. The native files do not import Mathlib; bridge files go into the existing comparison layer. Controls are no substitute for Lean. No production source, graph, catalogue or build settings are changed.

## Result and remaining obligations

Independent review required. A physical interference readout, experimental time, autonomous synchronization, event selection and per-mode long-time limits are not claimed. No new proof obligation for these out-of-scope targets; existing CL-57 and CL-94 retain their separate scope.

## Integration and paper placement

Paper E, EW-O3. Keep the actual native word/plane statements separate from the positive orientation, normed coordinate identification and real-limit comparison. Integration must replay the native and comparison targets on the real host, bind the exact declarations and assumptions, and retain the r=P degeneration and native parity correction.
