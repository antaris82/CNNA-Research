# CL-299: native finite clock and carried comparison

## Statement and scope

Claim 4df715cb85d3475490531dfd59ae0b49, claim basis a6ccf88011a5a6c51af9431525728c52ccff7297, replay source 96e673216cff63171d6b059e3c04358286c2cfb7. Lean 4.35.0. Positive native finite temporal reference, relative parity and boundary compression, native finite error accumulation, exact selected clock probe on the completed Ω carrier, and a continuously carried pair of disjoint comparison cells in one actual Ω state. Partial: no autonomous collision-dependent clock generator or physical proper-time postulate.

## Reuse and dependencies

ClockAxis already proves the algebra of the symmetrized axes; ModeClock supplies the gapped native band; CL-293 provides two-sided error enclosure; TreeCellCoordinates provides the signed address and finite prefix; OmegaCellTreeN supplies exact carrier/path cone equality and frame rotation pairing laws. The stock StateReduction variance theorem concerns an algebraic vector state. The new statements reuse and connect these results, not reintroduce them. support.tsv pins all study dependencies and relevant production source and analysis at both claim and replay source.

## Derivation and countercheck

Proof authors ChatGPT (original clock, native band, finite carrier study and analytic proposal) and Dot (native filter coefficients, alternative contractive polynomial with explicit geometric deficit, parity pullback and support, finite window, actual disjoint carried pair and two-mode variance, analytic disturbance bound and tests). Claude's earlier review is not authorship. ANALYSIS.md states each new theorem's scope and separates the native and analytic parts. checks.py includes exact rational coefficient, filter, variance and parity/boundary controls and a separately marked floating noncommuting matrix test. No raw original collision trajectory is claimed.

## Primary sources

Pinned repository sources: Paper H autonomous_collision analysis/additive.md, ports.md and bands.md, relational_motion analysis/dispersion.md; ClockAxis, ModeClock, native cell coordinates and Ω response orbit; CL-293 sealed ClockBranch and ClockReadoutBound; Phase3_0114.StateReduction variance. No external empirical claim.

## Implementation and build evidence

Five new native modules: NativeClockFilter, RelativeClockStencil, ContractiveClock, ClockPacketWindow, CarriedClockPair. Build replay, independent kernel checker and environment-wide per-module constant axiom enumeration; standalone audit is inert .lean.txt, not imported by production. Source scan, exact tests and separate matrix checks supplied. See replay.txt.

## Result and remaining obligations

Partial. Finite positive band read, native window, relative parity and exact boundary-order distinctions are proved. For any positive e≤1 the alternative polynomial obeys an explicit geometric deficit (1−e)(1−e/2)^n without classical axioms. Two separate comparison coordinates can be carried in one actual Ω state by prescribed disjoint rotations while preserving the energy pairing. The analytic disturbance bound separates accumulated mean read from variance. Not yet a proof of the original filter's integral estimate in Lean, a full compressed operator on the actual joint collision packet, autonomous reference choice/coupling or a preparation-independent synchronization law. In particular, the proof is not physical time derivation. The existing CL-299 describes these remaining gaps; no duplicate follow-up is created.

## Integration and paper placement

Paper F elapsed clock response with Paper H native relational-motion and autonomous-collision references. Native statements and analytic physical comparison remain separate. No production or catalogue source changes.
