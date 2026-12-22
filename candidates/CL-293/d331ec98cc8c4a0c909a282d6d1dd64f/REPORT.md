# CL-293: Clock readout separation, common wave-number window, and echo ambiguity

## Statement and scope

Claim d331ec98cc8c4a0c909a282d6d1dd64f. Claim basis aae9b914706f4b8bc78ed6b7e7d3ae618a98ea51; replay source 50c01d6030b60e6f3b90e146b3b3b54bf93e9bc1. Native Lean 4.35.0. `band_edge_readings` proves exact separation of the normalized neighbouring and cell readouts at the existing native band-edge mode. `actual_cell_quadratic` binds the small chord window to a genuine normalized eigenmode and proves the error bound. `transported_window` bounds the transported phase against the same comparison rate from explicitly named numerator input estimates. `EchoAmbiguity.no_estimator` refutes unique two-way offset inference with independent unknown nonnegative delays, not every physical exchange law.

## Reuse and dependencies

Pinned `ModeClock`, `NativeMode`, `SymbolRead`, `RelativeClock` and `JointStep` supply the native mode, response factors, spectrum and channel definitions. `NativeMode.rest_agreement` and `NativeMode.moving_disagreement` already establish the two trace-response facts; they are not copied. The analytical dispersion calculations already existed in the pinned study. The novel proofs are normalization of the two native readings, the exact (1-cos k) factor with quadratic control, the ordered error-transfer lemma built on the native phase core, and two-way inferential ambiguity. `ClockBranch` is the previously checked local supplement; only its phase core is used for CL-293.

## Derivation and countercheck

Proof authors: ChatGPT (existing native mode and original analytic comparison) and Dot (new Lean bridge, transported-window estimate and echo ambiguity). Claude's evidence note is not proof authorship. The cell reading is the neighbouring reading times the real spatial phase coordinate. The defect identity and normalization prove a direct quadratic bound on the cell-minus-neighbour discrepancy, with sign made explicit in `actual_cell_quadratic`. The phase read is compared by bounded signed intervals, avoiding a global sign-decision axiom. The notes derive uniform explicit coefficients and strict separation of all three angular rates on the positive branch at (k=\pi/2). At a fixed positive outward delay, shifting the unknown offset can leave the entire echo record unchanged even when the offset drift is varied between exchanges.

## Primary sources

Primary math sources checked: the pinned repository Lean modules named above and the original phase/readout derivation in the pinned `relational_motion/analysis/dispersion.md`. The new analytical comparison is in ANGLE-ANALYSIS.md. No external empirical or priority claim is made.

## Implementation and build evidence

The isolated build compiles the three candidate modules with warnings treated as errors. NativeMode is also rebuilt and included in the kernel and exhaustive module-constant axiom audit. Reproducible commands and support fingerprints are included. The audit probe is outside the proof import graph. Earlier failed rewrite attempts were corrected before sealing. The numerical angles are not reproduced through a new axiom or a classical import.

## Result and remaining obligations

Partial. The error transfer and native chord bound are formal. The trigonometric input and strict third-clock separation have an explicit analytic proof, not native trigonometric Lean endpoints. No proof of preparation-independent synchronization, or physical counterexample on the actual overlap carrier, follows from the generic echo ambiguity: one must bind the admissible delays and the reference state to an actual transmission/return step. The transport-rate interpretation uses the spectral group velocity; identification with arbitrary real packet centroids is not assumed.

## Integration and paper placement

Paper F / H boundary: keep the native mode facts on their existing statements. Any integration of this supplement should place the comparison and no-estimator result separately, then cross-link to the packet bridge in CL-292. The eventual physical signalling law belongs to the actual response carrier, not to the auxiliary discrete tree metric. No production import or registry change is part of this candidate.
