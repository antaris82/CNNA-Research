## Statement and scope

CL-209, claim 2c7cfb11e1e2428b8da5745692114883. Exact source ec8c9f950fc59440019fac1dd24238da966d402c; event-only replay target 2a520e4e7e5346c9bee8c0a4aa3d1856e96e498b, tree 98648f598a1dbd1d5cdd0e140de1c66d258b285c. Lean 4.35.0. On any two disjoint native Response block ranges at a common Omega pin, use the supplied 88-slot signed schedule: 43 pairs of forward rounds, one forward round, 43 pairs of backward rounds, one backward round (one slot per pair or singleton). The driver round is the existing four-reflection word and a backward round swaps the cuts, i.e. reverses those four letters. The schedule combines these rounds with the certified unit increments of the actual arity-five reference sampler, at any nonnegative rational start offset. The one actual primitive word returns every state in the driver block and acts as exactly 125 consecutive data rounds on every state in the data range. It has 696 driver letters and 500 data letters, total 1196; no cancellation or omitted reverse operations in the cost. No decoder or decision rule is assumed to arise from the Response.

## Reuse and dependencies

The exact sealed support sources and hashes are in support.tsv. Reuse ParallelClockWord.primitive_cuts_evaluate, exact_primitive_cut_count, double_off and double_keeps, the actual response-step inverse, and ChordFiveCycle.cycle_increment_at_any_offset and native increment_compose. The two selected blocks are on the same carrier; disjointness and projection range are the only hypotheses needed for the word action. The prior sealed candidates contain separate words, equal-rate banks and a minimal arithmetic cycle but not this unequal signed driver with a data interleaving. The account claims the prepared cycle and its explicit word action, not the physical origin of the schedule.

## Derivation and countercheck

The forward powers trace exponents 0,2,…,86,87, and the negative powers trace 85,83,…,1,0. In the chronological native word, reversing each driver round amounts to swapping its two cuts. The driver has 87 forward and 87 backward rounds. Each data round is identity on the driver range, and vice versa, including backward driver rounds, so the two projected actions of the *same* interleaving can be calculated separately. Telescope the certified cumulative increments over 88 unit slots to get the data power 125. The exact primitive count uses the source word rather than effective angular distance.

The independent exact-rational control uses the actual arity-five two-dimensional chart, builds all 88 cut-energy codes and a midpoint interval decoder for the pair of supplied driver/data actions. It checks start-slot equivalents for each of the 88 rational residue classes and all 7744 tested transitions. The 77 separating thresholds and robustness margin are tested independently, not Lean endpoints. An initial decoder error within that one-time margin keeps the same branches under the certified isometries, but repeated noise and an autonomous implementation are outside scope. For powers of this same driver round any closed tour of 88 distinct integer exponent states has total power variation at least 174, since it must traverse the span at least twice. This analytical optimality argument concerns only the chosen single-pair power encoding, not arbitrary native words.

## Primary sources

Project primary source: Paper H CLOCKS.md §§1–2 on the actual chord, orthogonal sibling channels and primitive round order, https://github.com/antaris82/CNNA-Research/blob/ec8c9f950fc59440019fac1dd24238da966d402c/knowledge/reports/PAPER_H/CLOCKS.md. The branch and start choice are inputs to this explicit control. This proof neither assumes nor derives synchronization from an external clock model.

## Implementation and build evidence

ChordZigzagDriver.lean is isolated and native. The key endpoints are driver_return, driver_cost, schedule_round_count, signed_cycle_cost, and actual_signed_cycle. replay.txt verifies the exact support files, builds pinned native dependencies, recompiles all support files and candidate, replays with leanchecker, enumerates every candidate-module constant with a temporary external axiom audit, and runs an independent exact-rational control. See build.log, axioms.log and control.log. No ordinary Nat/Int/Rat/Fin arithmetic in the candidate and no new axiom, hold override, gate exception or production source change.

## Result and remaining obligations

Partial CL-209: native signed traversal, return and actual two-lane primitive action and costs, under supplied schedule. The energy-code thresholds and their numerical margin are external rational calculations. The clock still requires supplied phase initialization, intervals and decisions. There is no derivation of the branch selection or a claim that one state-independent unitary implements this feedback law. The pre-existing CL-209 continuum and covariance requirements remain open. No new proof obligation for the deliberately excluded extensions is introduced.

## Integration and paper placement

Paper H, CLOCKS.md §§1–2, next to the positive arity-five cycle and fixed phase negative controls. Integrate with independently reviewed dependencies only. Keep the externally supplied branching separate from the construction of the actual Response state carrier.
