## Statement and scope

CL-209, claim 97629a1f94d0489e933d632fd467cba8. Source baseline f70648b2db19868ee6c7e1d421f2aa5d89a2bc6c; isolated checkout 3a2b5ae7992d5518c1ce7d23ec43e97eb77ea243 is its event-only child. Native Lean 4.35.0. For a finite list of nonnegative QStar frequencies and weights (E_j,w_j), and a positive rational band [a,b], let m be the sum of weights in the closed interval. Then m≤(a+b)R for R=Σ_j w_j E_j/(ab+E_j²). The exact zero-probe consequence, both low- and high-frequency upper controls, and equality for an atom at the lower endpoint are formalized. The filter does not divide by the measured response, and the proof does not assume normalized total weight.

On the actual Ω carrier, the tapered O6 quadrature sends the first lateral Haar mode to a multiple of the next mode. Its squared norm is exactly the rational taper parameter r, independently of every admissible window. For the actual finite count cutoff of the Paper G clock draft, of depth at least two, scaled by a supplied rational ω≥0, the first mode is annihilated while that quadrature vector is an eigenvector at ω. The discrete spectral data of this vector for this cutoff are the one atom (ω,r), interpreted as zero measure when r=0. The counted band contains weight r when it contains ω, and no weight when it misses ω. No construction here selects ω, a physical time action, or a full Ω vacuum.

## Reuse and dependencies

Project Paper H/order and LIMITS delimit the same-clock question; Paper H/SPECTRUM.md §1 has the analytical continuous transform. A grep of native modules, Paper H drafts and sealed CL-209 attempts found no finite rational band filter or bound. CommonModulus.lean addresses the separate norm topology obstruction. CL-202/GGeneratorDraft and Paper G's GGlobalClockDraft supply the compatible count cutoffs; the binding here uses its exact clockCut_mode and clockCut_positive. The quadrature coefficients, exact vacuum variance, lateral modes and zero lowering come from Phase3_0203.FoilO6QuadratureUncertainty and its existing tapered-window support. In particular ff_o6_taper_vacuum_energies supplies the actual weight; a free spectral table is not substituted for the concrete O6 test. The ten draft supports are pinned in support.tsv and recompiled from this snapshot.

## Derivation and countercheck

The exact factorization (a+b)E−(ab+E²)=(E−a)(b−E) is checked with the existing kernel polynomial certificate. Inside the band it gives 1/(a+b)≤E/(ab+E²); outside the band the included mass is zero while the rational kernel remains nonnegative. Nonnegative weights preserve the inequality under a finite sum. At E=a the product vanishes, giving equality for a singleton and proving sharpness of the uniform factor a+b. At E>0 the kernel is at most 1/E; at E≥0 it is at most E/(ab). These inequalities explain two different ways to make the filter small without reducing total weight. The exact Fraction tests check the factorization, endpoints, 4096 mixtures and both escape controls.

For the concrete O6 binding, lowering at the first mode is zero and raising has image proportional to the second. Its squared amplitude is r. The represented count cutoff sees zero on the first mode and count one on the second. Scaling the cutoff by the same prescribed ω then gives the claimed finite atom on this exact carrier. Its positive-band occupation is a statement about that excitation vector and that count comparator, not about the spectrum of the separate symmetric ladder-energy operator. The finite rational proof controls the Laplace statistic only once it is given by the spectral formula. Neither a uniform bounds/tightness hypothesis nor the passage to a continuous positive-energy representation has been established here.

## Primary sources

Project Paper H, SPECTRUM.md §1 at f70648b2, contains the positive-band Laplace transform and its scope: https://github.com/antaris82/CNNA-Research/blob/f70648b2db19868ee6c7e1d421f2aa5d89a2bc6c/knowledge/reports/PAPER_H/SPECTRUM.md . M. H. Stone, On One-Parameter Unitary Groups in Hilbert Space, Ann. Math. 33 (1932), 643–648, Theorem B, DOI 10.2307/1968538, gives the spectral resolution for an existing continuous unitary one-parameter group. Checked the primary text. Its continuity and group hypotheses are not derived from the CNNA cutoff; its integral construction is not imported by the native proof.

## Implementation and build evidence

FiniteVacuumBand.lean and ActualVacuumBand.lean are unregistered native modules. Targeted dependencies built with pinned Lean 4.35.0/Lake using 1074 jobs; compiled the pinned count support from source, then compiled and replayed the two modules. build.log, full-build.log and support-build.log record the actual commands and results. Sixteen theorem endpoints and an all-constants Lean.collectAxioms scan including private/generated auxiliaries are attached. Source scan applies to the submitted modules. No production modification, classical choice, extra axioms, native_decide, or mathlib.

## Result and remaining obligations

Partial CL-209. The finite rational positive-band bound, its optimal factor, and its concrete O6 cutoff instance are proved. Continuous commutator convergence and spectral tightness, common physical-time calibration, and the spectral covariance/cone/boost questions are not settled. They are already tracked in CL-209/210 and the Paper H limit programme; no duplicate follow-up was created. Do not equate the abstract finite-band criterion or this local excitation with a physical vacuum, detectable event, temperature, or relativistic field representation.

## Integration and paper placement

Paper H, Spectra under changes of scale, with a pointer to the Paper G finite count. If independently approved, keep the rational finite-atom lemma separate from the actual cutoff adapter. Integrate the adapter only after its pinned Paper G count dependencies become available through the production import graph. The continuous Laplace and spectral statements retain their separate hypotheses.
