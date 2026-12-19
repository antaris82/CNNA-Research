## Statement and scope

CL-220, claim fbd60bd6b8554dfcbd64aa8cc63212c7. Source c90be4a94218da97eb3543ee61aadb34d79eedd3; isolated reservation 536b6c09ef278c67e2a23bbfa132dc1b8ef9ab55, tree 1608f1c26de30b47dfa5aef945415856f2fd6bf0. On the fixed autonomous dual-mark Response step and actual completed Haar carrier, the full mark family through a finite horizon, together with total energy, cannot determine the next signed true-channel sample. The optimal uniform prediction error on the unit-energy sphere is exactly one at every finite horizon. Separately, universal strong convergence and universal common realization with the prescribed tail tightness are equivalent to LPO for the Boolean-stream test family. Neither principle is assumed.

## Reuse and dependencies

Reuses the exact pinned RegionalLogicDraft and its equal-energy, finite compatibility, diagonal hit, and logical-equivalence results. The actual delayed two-mark carrier and sample adjoint are in SharedRecordFiniteHistory, not an external sequence model. The new proof uses negation covariance of the actual step, total energy pairing, and stock constructive Cauchy–Schwarz. Checked the stock delayed-precursor and draft results; no previously sealed CL-220 candidate or matching optimal signed prediction endpoint was found.

## Derivation and countercheck

At any horizon N, prepare the true-channel precursor at age N+1 and its negative. Both have unit energy, and both are silent at all recorded ages and both channels through N. Their next signed samples are +1 and −1. Any criterion depending only on those records and total energy gives the same scalar prediction for both. The absolute-value triangle inequality forces maximum error at least one. Conversely the constant zero map attains one as a uniform upper bound for unit states because the signed sample is a pairing with a unit precursor. The exact rational fixture illustrates the two extrema separately; the state and metric argument itself is in Lean. Negation does not give a different energy or a different Born weight, so this is not a two-event or frequency claim.

The pinned draft distinguishes silence-or-not (WLPO), obtaining a witnessed hit from negated silence (Markov), and hit-or-silence (LPO). It proves equality of finite overlapping records, equivalent strong convergence and tight common realization, and realization by the limit. The wrapper composes the latter two equivalences into the universal tight-realization/LPO endpoint. Arbitrary common realizability without the tightness estimate remains distinct and is not classified here. No stochastic rule or physical clock is implied.

## Primary sources

Project primary sources: [Paper H detector logic](https://github.com/antaris82/CNNA-Research/blob/c90be4a94218da97eb3543ee61aadb34d79eedd3/knowledge/reports/PAPER_H/local_global/LOGIC.md) and [SharedRecordFiniteHistory](https://github.com/antaris82/CNNA-Research/blob/c90be4a94218da97eb3543ee61aadb34d79eedd3/PHASE_III/Phase3_0154/SharedRecordFiniteHistory.lean). The finite-history strengthening uses the existing carrier, absolute value and Cauchy–Schwarz, not a measurement interpretation from outside the model.

## Implementation and build evidence

RegionalPredictionLimit.lean: signed_divergence, lower_bound, unit_sample_cap, optimal_bound_iff and all_tight_iff_lpo. replay.txt recompiles the bound RegionalLogicDraft and the new module using Lean 4.35.0, replays the kernel with leanchecker, audits all constants of both isolated modules including private and generated auxiliaries, and runs an exact fixture. See build.log, axioms.log, control.log and claim-gate.log. No active module or registered audit was changed.

## Result and remaining obligations

Candidate-ready for the stated CL-220 reduction, with arbitrary realizability explicitly distinguished as in the catalogued requirement. This does not decide which detector event occurs. Independent verification and integration are still required. No duplicate child obligation is created.

## Integration and paper placement

Paper H, local_global/LOGIC.md. Retain the full information restriction in the predictor statement and distinguish signed sample from energy, and logical equivalence from adoption of an axiom.
