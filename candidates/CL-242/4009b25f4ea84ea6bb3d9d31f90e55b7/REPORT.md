# CL-242: exact fixed-edge calibration and reduction to a scalar phase

## Statement and scope

This is a partial native solution on `OmegaHaarNamedEnergyCompletion p` at a fixed root `p`. Reservation `4009b25f4ea84ea6bb3d9d31f90e55b7`; canonical reservation base `12d90fd7405d18a7d2deaa7aa388f89db20222a1`; replay head `26835d6f1feeec8d0f5b40d8f2da71c259151c50`. Lean 4.35.0.

For fixed widths and a fixed input edge, the prescribed initialization and its next two signed even reads determine all even reads. The increment sign test detects exactly the binary–ternary and ternary–nonary resonances. The finite chord and all same-row matrix entries are exact. For growing widths and any given native count schedule, if its actual scalar cosine read tends to a named phase coordinate $c$ with $c^2\le 1$, the actual turns converge weakly on the entire fixed carrier to $I+(c-1)P$, where $P$ is the existing coordinate mask selecting the fixed root's outgoing edges. This last result does not assume a limiting operator or an operator density principle as a premise; only the scalar phase convergence is assumed.

## Reuse and dependencies

The previously unsealed `knowledge/reports/PAPER_H/transport/EdgeReturnDraft.lean` supplies the exact recurrence, calibration, resonance, and single-edge prediction. `FixedEdgeReturn.lean` rebinds its two draft imports to the registered `Phase3_0231.CL229RootLayer` and `Phase3_0220.CL218StarOverlap` without modifying its declarations. CL-219 supplies the native recurrence and arity classification; CL-221 supplies turn isometry; CL-229 supplies the all-powers uniform bound on an off-row unit edge. `TreeAnalysis.ApproxClosure` supplies constructive scalar limit arithmetic and `Phase3_0001.CompletionContracts` provides exhaustion tail estimates on the actual named completion. The native mask is `Phase3_0089.NamedEdgeMask`; no new completion or smooth tree metric is posited.

`CLOCK.md` already gives the same-row formula and fixed-trunk weak limit analytically. `MovingReadDraft.lean` instead starts with a given weak limit and treats moving tests. `FoilChordClock.lean` proves a separate classical comparison theorem for a fixed chart fed by transported moving two-mode states; it is not the fixed-carrier native conclusion certified here. `RayDecisionPrinciples.lean` is existing formalization, not a new task. No LPO proposition enters the new theorems.

## Derivation and countercheck

Proof authors: ChatGPT (original draft and analytical construction in `EdgeReturnDraft.lean` and `CLOCK.md`); Dot (registered rebinding, exact cross-edge recurrence and its Chebyshev normalization, all-edge and operator limits, negative control, and evidence). The exposition and tail comparison reuse the prior research direction. An independent reviewer must not be either author.

`FixedEdgeMatrix.entries` proves a shared polynomial recurrence for the exact cross terms with two independently indexed outgoing edges. `FixedEdgePhase.doubled_recurrence` identifies the normalized scalar as the cosine recurrence by its initial pair; `FixedEdgePhaseLimit.entry_cosine` obtains the coefficient ρ_m times the finite-width diagonal correction without division on the carrier. `FixedEdgeOffRow` uses the uniform off-row bound and isometry; for an on-row input paired with an off-row test, subtract the evolved test using exact preservation of the pair. Two explicit finite projections and Cauchy–Schwarz extend the matrix criterion to arbitrary named inputs and tests in `FixedCarrierOperatorWeak.weak_of_edges`. The finite-packet cut is chosen inside each fixed tolerance proof, not by choice from a collection of existence statements. The native contract and weak result are `FixedCarrierClock.controlled_visible` and `FixedCarrierClockLimit.fixed_carrier_weak_limit`.

`FixedCarrierClockLimit.no_composition` gives an actual unit-edge witness: applying the visible operator with coefficient zero twice annihilates its root-edge read, whereas the coefficient minus one gives the negative read. Thus the coefficients of cosine at quarter- and half-turn do not give a time group on the fixed carrier. The weak limit is not a strong completion in general. The replay separately runs the stock exact Fraction test on 253 arity pairs (4301 energy checks, 3795 recurrence checks), including both resonances.

## Primary sources

This package compares only the pinned project primary proofs and research derivations above, not an external priority or physics claim. The exact native comparison is defined by the paired turn, the reads in `RETURN.md`, and the finite predicates used there; no external literature theorem is used in the proofs.

## Implementation and build evidence

Eleven candidate modules, isolated from production. `replay.txt` specifies the targeted production supports, clean candidate compilation, kernel checks, external all-constant `Lean.collectAxioms` audit, and rational control. `support.tsv` binds source bytes at both the claim and replay revisions. The isolated candidate compiler and kernel checker used the pinned 4.35.0 toolchain and verified source-equivalent cached support plus targeted additional registered support builds; a full production rebuild was not run. `build.log`, `kernel.log`, `axioms.log`, and `rational-control.log` are actual outputs. `AuditAll.lean.txt` is external audit text, not an imported candidate module.

## Result and remaining obligations

Partial. Exact finite calibration and the resonance test are closed at candidate level; the all-carrier weak limit is now native conditional on the scalar phase limit. `FixedCarrierChordScale.chord_squared` binds the actual fixed-edge squared chord to $16\rho_q\rho_h\mu(1-\mu)$. The remaining part of CL-242 is the native quantified step from accumulated chord length to convergence of the scalar phase for chord-scaled counts. No new or duplicate blocking child is added for that same remaining target.

Analytical cross-check, not a Lean conclusion: let $\alpha=4\arcsin\sqrt\mu$ and $\Delta=4\sqrt{\rho_q\rho_h\,\mu(1-\mu)}$, where $h>q\ge2$. The elementary integral bound $x\le\arcsin x\le x/\sqrt{1-x^2}$ gives $\sqrt{\rho_q\rho_h}(1-\mu)\le\Delta/\alpha\le1$. Since $\mu<1/q$, the deficit is at most $3/q$, and $|\alpha/\Delta-1|\le12/q$ using the lower bound $1/4$. Thus $|r\alpha-s|\le|r\Delta-s|+12r\Delta/q$ for the nonnegative integer count $r$. An explicitly given positive rational chord approximation with relative error $\eta<1$ and a nonnegative rational target approximation can be divided and rounded down only in the rationals. The rounding error is then bounded by the rational chord, the chord substitution error by $\eta\,\widehat s/(1-\eta)$, and target error separately. This route avoids postulating a real floor or a general selection principle, but the needed constructive scalar-angle theorem with error bound still needs native formalization.

## Integration and paper placement

Register only after independent verification and protocol acceptance. Keep the two-scale distinction in Paper H: exact discrete Ω and its cyclic Response belong to the bottom construction; the fixed-carrier response limit is a middle comparison, not a completion of the underlying tree into a smooth metric and not a derivation of physical time or full continuum. Treat a strong two-mode comparison on transported states separately from the fixed-carrier weak family.
