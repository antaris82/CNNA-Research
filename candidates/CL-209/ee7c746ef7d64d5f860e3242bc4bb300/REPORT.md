## Statement and scope

CL-209, claim ee7c746ef7d64d5f860e3242bc4bb300. Source 741aa398ec628f4c7ecf9d989b40afe429a7baea; isolated reservation 99dd367ed58bd3b479a4b40f64592d1a51020e2e, tree ef73d1804f99d93f56b2e5b4cc198ac48075f175. The arity-five error floor of 44/125 is attained on all four signed data probes by an explicit additive map on the same completed Ω Response energy carrier, assuming the driver states are orthogonal to the unit data probe. This hypothesis is met whenever they are in the stock disjoint blocks carrying driver and data, respectively.

## Reuse and dependencies

The earlier ChordDataControl candidate verified the lower bound, but midpoint attainment was only analytic there. This formalizes attainment through an actual full-carrier map using existing Haar pairing, real scaling, energy distance and sector orthogonality. ChordDataControl supplies target_distance, floorError and the lower bound; ParallelClockWord.orthogonal_blocks supplies the disjoint-block criterion. No claim is made for independent unitary or primitive implementation of the comparison map.

## Derivation and countercheck

Let y be the unit data direction and u=Vy, v=V²y the two native round targets. Define m=(u+v)/2 and T(x)=⟨y,x⟩m. The full-carrier map is additive. On input b+y with ⟨y,b⟩=0 it produces m; on b−y it produces −m. Subtracting either target leaves half the target difference, up to sign. By the previously checked chord equality, each of the four distances is exactly 44/125. The exact rational control independently checks the matrix midpoint and all four rank-one fixture outputs. It does not replace the Lean proof.

## Primary sources

Project primary sources: [CLOCKS.md](https://github.com/antaris82/CNNA-Research/blob/741aa398ec628f4c7ecf9d989b40afe429a7baea/knowledge/reports/PAPER_H/CLOCKS.md) and [the lower-bound proof](https://github.com/antaris82/CNNA-Research/commit/8deea4182fdd13b9e4daae8dfc99d7e03c8db63c). The equality is derived from the native metric and pairing; no external control or quantum theorem is used.

## Implementation and build evidence

ChordDataSharpness.lean, with endpoints probe_add, signed_distance, midpoint_distance_left, midpoint_distance_right, actual_data_attains_floor and disjoint_driver_invisible. replay.txt checks source hashes, compiles the pinned native dependencies and candidate, replays with leanchecker, then audits every constant of the isolated candidate with an external temporary scan. No registered audit or active source was changed. Raw evidence in build.log, axioms.log, control.log and claim-gate.log.

## Result and remaining obligations

Partial CL-209. The prior lower bound is sharp in the larger class of additive data outputs and for the four tested vectors under the stated orthogonality condition. This positive comparison is deliberately phase-blind and is not a unitary, a native word, a physical control or evidence of autonomous selection. Uniform attainment on arbitrary probes, primitive realization, coupled encodings and a common continuum limit are not asserted. The existing CL-209 questions remain open; no new child obligation is needed for this comparison.

## Integration and paper placement

Paper H, beside the lower bound and signed cadence. Keep the attained comparison minimum separate from primitive reachability, autonomous advancement and physical time.
