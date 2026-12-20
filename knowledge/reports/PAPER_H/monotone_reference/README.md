# Monotone collective reference and the exact-latch obstruction

Analytical follow-up to CL-282, separate proof obligations CL-283–287, unsealed analytical drafts.

- CL-283 [MONOTONE](MONOTONE.md): fixed Fourier-compressed effect, strict ordering on every unit orbit, common half-read and uniform local slope for native edge preparations, read recovery from smaller remaining gaps when a selected gap vanishes, and invariant relational offset comparison.
- CL-284 [RECORD](RECORD.md): exact finite-time residency/plateau obstruction for a bounded autonomous group, coupling/speed tradeoff for approximate storage; distinct from finite-word CL-281 and finite-span CL-153.
- CL-285 [FEEDBACK](FEEDBACK.md): applying the native common-writer budget to the energy-threshold decision; scalar feedback merely reparametrizes the same orbit and cannot restore a lost gap.
- CL-286 [COUPLED](COUPLED.md): positive same-carrier noncommuting generator comparison regenerates a missing gap and then loses it periodically; autonomous choice and retention not derived.
- CL-287 [STABILIZE](STABILIZE.md): positive operator-weighted regenerative comparison, genuine asymptotic nonzero collective read, uniform lower bound for each original edge.
- [LITERATURE](LITERATURE.md): established time observable and positive-energy analyticity comparisons.
- [control.py](control.py): finite numerical controls only.

Finite checks: 18 two-way gap/Fourier integrations, 4 flat narrow-band controls, 63 angle-bound tests, 9 margin tests, 81 scalar-flow samples and 54 coupled matrix comparisons; see [control-result.json](control-result.json). In addition 32 exact quartic/rational-sum checks and 95 spectral-weighted matrix comparisons in [stabilize-result.json](stabilize-result.json) and [stabilize_check.py](stabilize_check.py). These are not Lean proofs of any infinite assertion.

No fresh Lean toolchain in the current environment; no new kernel claim. In particular a mathematical effect is not an implemented native instrument. Neither the selection of its spectral gauge, threshold, native feedback mechanism, replenishment of a lost gap, nor a single exclusive event is derived from the native dynamics. The autonomous refinement and record construction (CL-282) remains open.
