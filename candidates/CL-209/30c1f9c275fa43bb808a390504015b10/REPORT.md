## Statement and scope

CL-209, claim 30c1f9c275fa43bb808a390504015b10. Source baseline e3c7def403c3d25b4ef3635dd43ab48a7c2889a8; isolated checkout dca6f20271043845bba3e12152b8434449eaeecf is its event-only child. Pinned Lean 4.35.0. On the existing native named Ω Response carrier, compare the actual tapered O6 symmetric energy with the actual represented finite count cutoff of Paper G. Use the same lateral site and first three modes. For taper parameter r≥0 and window M≥2 the two signed neighboring energy gaps are g₀=2r−2r/M and g₁=2r−6r/M. The actual count has gap ω for both included transitions, with a count cutoff including all three modes. Exact calibration to the first gap uniquely gives ω=g₀. If r>0 it cannot also match the second gap at any finite admissible window. Among nonnegative rational rates the smallest tolerance simultaneously bounding both errors is 2r/M, attained at ω*=2r−4r/M. Comparison is in common numerical generator units, not an identification of units of physical energy and time.

The first-gap calibration gives the excitation in the preceding CL-209 vacuum-band candidate the exact finite count eigenvalue g₀ and preserves its squared weight r. For M≥2^(k+1), the first rate differs below 2r by at most r·2^(−k); r≤g₀ already for M≥2. The rate is an internal relative calibration under the specified matching criterion. Neither the taper parameter nor the choice of physical clock is derived here.

## Reuse and dependencies

Phase3_0204.FoilO6EnergyGaps already proves ff_o6_taper_gap_formula, actual level/raising-commutator formulas, the small-window opposite-gap example, and estimates against the fixed harmonic limit 2r. The new result does not repeat those: it tests all single-rate calibrations against two actual included transitions, proves an optimal achievable tolerance and binds the previous vacuum atom to the uniquely first-matching gap. GGlobalClockDraft.clockCut_mode provides the represented count action and ActualVacuumBand.vacuum_atom_data supplies the actual quadrature eigenvector and weight identity for supplied rates. Twelve nonproduction supports are pinned in support.tsv and recompiled from this snapshot. CL-143 and the finite-vacuum work already distinguish the limiting fixed arm from finite taper; they do not supply this two-transition optimal rate. The R249 chord/carry constructions (CL-213) are not used to insert a physical time unit.

## Derivation and countercheck

Take d=2r/M. Exact substitution of the native count values zero, one and two into the existing taper formula gives the rational rates g₀=2r−d and g₁=g₀−2d. The real embedding preserves the equations and identifies the rational fit uniquely. The represented count cutoff acts diagonally on the same lateral modes with levels ωj, so its consecutive expectation difference is exactly ω. If both signed gaps lie within ε of ω, then g₀≤ω+ε≤g₁+2ε, giving d≤ε. At the midpoint g₀−d both errors equal d, and M≥2 ensures this midpoint is nonnegative. At r>0, d>0 excludes an exact common rate. If the requirement is instead to match the first excitation exactly, the second gap misses by 2d=4r/M. The dyadic bound comes from monotonicity of rational reciprocals and the native dyadic halving rule. The exact counterchecks compute the tapered levels directly, test the midpoint and neighboring rates, and include opposite/zero signed second gaps and the r=0 degeneracy. A negative signed next gap is not a negative spectral frequency of the positive count comparator.

## Primary sources

Project Paper H, OSCILLATOR.md and SPECTRUM.md, and the actual source PHASE_III/Phase3_0204/FoilO6EnergyGaps.lean at e3c7def: https://github.com/antaris82/CNNA-Research/blob/e3c7def403c3d25b4ef3635dd43ab48a7c2889a8/PHASE_III/Phase3_0204/FoilO6EnergyGaps.lean . E. P. Wigner, Do the Equations of Motion Determine the Quantum Mechanical Commutation Relations?, Phys. Rev. 77 (1950), 711, DOI 10.1103/PhysRev.77.711, publisher abstract checked. Wigner distinguishes specifying Hamiltonian motion from uniqueness of the quantum commutation relations even for the oscillator. That is a comparison about independent assumptions, not a derivation of the native count cutoff or equivalence of the two operators studied here. No external theorem is needed for the finite arithmetic.

## Implementation and build evidence

ActualGapCalibration.lean is unregistered. Targeted pinned Lake dependencies (1075 jobs), support recompile, Lean compilation and separate leanchecker replay are included. Fourteen public theorem endpoints and an exhaustive collectAxioms scan of every new module constant, including private and generated declarations, are attached. No source changes outside this candidate, no Mathlib or classical-choice shortcut. Exact Fraction counterchecks are supplementary, not kernel or independent candidate review.

## Result and remaining obligations

Partial CL-209. The local first-gap calibration is explicit; a single exact affine count rate cannot simultaneously reproduce the first two actual finite tapered energy gaps at positive r, and the best finite error is known. The fixed-mode rate tends to 2r in the chosen generator units, but the premise tying the physical time to the symmetric O6 Hamiltonian is not established by this match. The continuum mode-count limit, spectral covariance, boosts, and any intrinsic physical scale remain open; the wider programme is already tracked in CL-209/210 and Paper H. No duplicate child obligation.

## Integration and paper placement

Paper H, local spectral calibration and scale limits. Reuse the Paper G actual count definitions and the earlier finite-band adapter only after their independent integration; keep the two-generator comparison distinct from a derivation of spacetime time or a global vacuum.
