## Statement and scope

CL-209, claim 459badd09e4c44e69399a08bfb0e58d9. Source baseline fb72ed23f089f96b3d3aa4e5f872e6b206088da3; isolated checkout 9f158005d0313d11d62cb58bade0927c9058cb95 is its event-only child. Pinned Lean 4.35.0. On the existing native named Ω Response carrier, take the actual tapered O6 symmetric energy at one lateral site and the actual represented Paper G count cutoff. For a finite taper of width M>0 and rational r≥0, the actual Haar mode j≤M has vacuum-relative energy D(j)=2rj−(2r/M)j². The count cutoff gives ωj when it includes the mode. These two comparators are evaluated on the same vectors, with the oscillator's vacuum level subtracted from the former.

For an even prefix K=2j≤M and a cutoff including K, any single count rate ω (without even a positivity requirement) that fits both actual energies at j and K to tolerance ε must obey 3ε≥rK²/M. A nonnegative rate ω=2r−2rK/M fits all actual modes of any prefix K≤M to tolerance rK²/(2M) provided the count cutoff includes the prefix. This is optimal order, not a claim that the displayed rate or the lower constant is the exact minimax. A separate exact fixed-offset estimate controls the defect of D(j+k)−D(j) from 2rk by (4r/M)kK when j+k≤K.

Both endpoint modes have symmetric energy r, and no admitted mode has lower energy on the tapered window. They are orthogonal; the first is annihilated by lowering, while lowering the last gives squared Response norm r. At positive r the top mode is therefore not a lowering vacuum even though the window energy read agrees exactly. Nothing here identifies an ambient vacuum, and the window claim does not include modes outside the taper.

## Reuse and dependencies

Phase3_0204.FoilO6EnergyGaps already gives the adjacent gap formula and actual diagonal action on each admitted Haar mode; the previous frequency candidate compares the first two signed gap values. This module sums the native gap law to a closed vacuum-relative level formula and compares full-prefix mode errors, not those adjacent gaps. The previous arity-rounding result compares the exact scaled count with response arity rates and does not compare the count with actual tapered energies. Paper H/OSCILLATOR.md likewise uses the exact count in the continuum comparison, while Paper H/SPECTRUM.md uses count for the two shell assignments. A source scan on the current main found no equivalent native growing-prefix obstruction or endpoint lowering distinction. The actual count action uses clockCut_mode in GGlobalClockDraft; ten draft sources are pinned and independently recompiled in this exact checkout, see support.tsv.

## Derivation and countercheck

The already-formalized neighboring gap becomes 2r−(2r/M)(2j+1). Native induction gives the quadratic formula. Let c=2r/M and d(j)=D(j)−ωj. Then 2d(j)−d(2j)=2cj², eliminating the adjustable linear rate exactly, so two errors of size at most ε require 3ε≥rK²/M. For ω=2r−cK the residual at mode j is c j(K−j), which lies between zero and cK²/4 by the completed square (K−2j)²≥0. The sign of this candidate rate follows from K≤M. The admitted endpoint levels are equal because D(j)=c j(M−j), and the last lowering norm uses the already-available last taper weight, whose square is r. The signed difference between adjacent fixed-offset observations has the separate defect c k(2j+k) rather than the absolute j² drift.

Analytically, for fixed r>0 and windows with K≤M, the lower and upper bounds give vanishing best uniform level error exactly at K=o(√M). For odd prefixes the same conclusion follows by testing the largest even subprefix; Lean checks the even witness and general upper bound, not a topology-level limit theorem. The fixed-offset estimate instead allows K=o(M) at fixed offset. The exact finite minimax can be written analytically as cA_K, where A_K=max_{1≤j<K} jK(K−j)/(K+j) and A_1=0: with t=(2r−ω)/c, a normalized tolerance A requires j−A/j≤t≤j+A/j, so the largest lower endpoint is K−A/K, and feasibility is exactly A≥A_K. That threshold and optimizer were counterchecked by exact rational Python arithmetic, not formalized in Lean here. The concrete certified rational bounds, not claims about a unitary group limit, are the submitted result.

## Primary sources

Project Paper H, OSCILLATOR.md and SPECTRUM.md at fb72ed2, distinguish the exact count and the supplied continuum time conventions: https://github.com/antaris82/CNNA-Research/blob/fb72ed23f089f96b3d3aa4e5f872e6b206088da3/knowledge/reports/PAPER_H/OSCILLATOR.md . The primary formal source for taper, gaps and lowering is PHASE_III/Phase3_0204/FoilO6EnergyGaps.lean and its imported O6 modules at the same pin. No external theorem is needed. The comparison is with the chosen local count generator and does not replace the independently stated spectral/continuity assumptions of Paper H/POINCARE.md.

## Implementation and build evidence

ActualPrefixSpectrum.lean is unregistered. Pinned Lean 4.35.0 targeted Lake dependency build (1075 jobs), support recompile, Lean compilation and separate leanchecker replay were executed. There are fifteen theorem endpoints and an exhaustive collectAxioms scan of every new module constant, including private and generated declarations. No source changes outside the candidate, no Mathlib or classical-choice shortcut. Fraction controls are supplementary and do not replace the Lean proof or independent review.

## Result and remaining obligations

Partial CL-209. The actual taper-versus-count prefix error and the different fixed-offset regime are now explicitly bounded, and the degeneracy of the energy read is distinguished from the lowering condition. Remaining: passage from finite response words to simultaneous phase approximants, and a continuous covariant spectral limit on the same intrinsically selected carrier. Those are already tracked under CL-207/209/210 and the related moving-probe obligations; no duplicate follow-up created.

## Integration and paper placement

Paper H, between the finite arity allocation and the continuum comparison. Use this as a check whenever a comparison identifies the same count with the actual tapered O6 Hamiltonian. For paper E/F a finite endpoint can share an energy read without sharing the preparation's annihilation property. Neither observation establishes physical time or a global ground state.
