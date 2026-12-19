## Statement and scope

CL-209, claim 5356a8bf57f1467a8bc94191e8f7ee70. Source dae8eeaf64f924c0865714d379a984ab505656d9; isolated event-only replay 22c1e2002f73cfddc1dbd50e77519e3e3d7bb85f (tree bc383afea27a8352fb88c64e1a7ad3e94c161b874cce2cd2ddfb5e1e7), Lean 4.35.0. Let w be the actual arity-five unit mode and V the two-response (four-reflection) round in its actual orthonormal chart. Two prescribed transitions of the zigzag are w→V²w and Vw→w. The squared energy separation strictly increases between these two outputs compared with the two inputs. The pairing likewise strictly decreases. Hence no fixed map preserving that separation, no fixed pairing isometry, and in particular no single fixed primitive Response word on the same driver can give these two transitions on their respective states.

This obstruction applies to the specific prescribed code states and update, not to all possible state encodings or to general autonomous Ω dynamics. Nonisometric maps, extra state coupled to the driver, state-dependent primitive words, or alternative encodings are not excluded by the proof. No collapse, autonomous clock, closed-system detector or GR claim is made.

## Reuse and dependencies

Reuses the actual R249 transport and chart pairing in Phase3_0199 and Phase3_0200, and the verified rational chord of ChordFiveCycle.lean. The two tested directions are positions zero and one of the exponent tour in ChordZigzagDriver: at exponent zero the next exponent is two; exponent one occurs just before closing to zero. That comparison protocol chooses different signed words. It is not being recompiled or modified here. Stock scan locates R240 periodicity obstructions and Paper H affine-controller draft statements for different input geometries, but no direct two-state distance obstruction for this driver itinerary. Support hashes and module closure are recorded.

## Derivation and countercheck

In the actual arity-five chart write a for the first coordinate of the four-reflection round matrix. The normalized one-response coefficient and its unit identity give a=1−d²/2 with d=88/125, hence 0<a<1. The input pair has overlap a; the prescribed output pair has overlap 2a²−1<a because (1−a)(2a+1)>0. Kernel-certified polynomial identities suffice; no angle or transcendence theorem is used. Unit modes have squared separation twice one minus twice the overlap, so the strict increase follows on the same effective Response carrier. Every fixed primitive word preserves the pairing by induction over its actual elementary reflections. The exact rational control verifies the corresponding matrix coordinates and both moves in the selected route. This is separate from energy threshold selection.

## Primary sources

Project primary source: Paper H CLOCKS.md §§1–2 and its actual R249 chart, https://github.com/antaris82/CNNA-Research/blob/dae8eeaf64f924c0865714d379a984ab505656d9/knowledge/reports/PAPER_H/CLOCKS.md. The prescribed signed itinerary and cost are in https://github.com/antaris82/CNNA-Research/commit/7a27d9146b071d261ba3184a55b1647484417343. No external theorem is needed for the finite inequality or the word-isometry inference.

## Implementation and build evidence

ChordDriverIsometry.lean is isolated and native. Key endpoints: actual_double, overlap_changes, separation_increases, no_fixed_distance_preserver, no_fixed_pair_preserver, and no_fixed_primitive_word. replay.txt verifies the exact support files, builds pinned native dependencies, recompiles all support files and candidate, replays with leanchecker, enumerates every candidate-module constant with a temporary external axiom audit, and runs an exact-arithmetic control. See build.log, axioms.log and control.log. No production code, audit exceptions or gate behavior changed.

## Result and remaining obligations

Partial CL-209: native exclusion of a fixed state-independent isometry on the tested driver states. This is stronger than observing that the signed route contains different words and narrower than a universal exclusion of coupled or feedback-driven dynamics. Which allowed structure could select those words without a supplied branch rule remains open. Global covariance and common continuum limits remain existing CL-209 requirements; the explicitly unclaimed settings are not new proof obligations.

## Integration and paper placement

Paper H, CLOCKS.md §§1–2, next to the signed positive control. Keep the obstruction about the effective Response states, not bare tree addresses, and distinguish exact word execution, fixed-word obstruction, choice of feedback, and any physical interpretation.
