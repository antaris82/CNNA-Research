## Statement and scope

CL-209, claim 9292376a55954bd4b4d7a51293c38672. Source main 8f7a316a7c796c22548476b4f768b70676e4c594, event-only replay at 41c060bddbd675661d6b133187ed02629d592e66 (tree a194e850875e939be3c13aa87a1329fc3265f6f7), Lean 4.35.0. At any nonnegative rational start time, the unit-interval round-count output of the actual R249 arity-five sampler has period 88, and every period valid on a whole tail is a multiple of 88. In a deterministic device driven by the same unit input on every step, if it emits those exact counts, the states visited at any two distinct positions within the first 88 steps are different. This is a lower bound on states used, not solely on the ability to store absolute counts. The existence of a period-88 cyclic output table gives the matching elementary finite-state construction; the Lean candidate establishes the underlying period, its minimality, and the injectivity bound rather than registering that table as a production controller.

## Reuse and dependencies

Hashed sealed sources are in support.tsv. Reuse ChordFiveCycle (actual chord 88/125, arbitrary-offset aligned shift, period 88), ChordCadenceDrift.shifted_cadence_bounded and cadence_alignment (bounded-error rate rigidity), ChordPartitionMemory.increment_exact, and native TreeN cancellation, order and path difference. The stock and Paper H draft scan did not locate the native lower bound for this sampler after an arbitrary offset. No production module or sealed package is modified. The first attempted reservation based at b8c2506 was not published after the main check detected the intervening P155–P186 reassessment. Resynchronization rehashed the 35 changed blobs and exact new tree, rebuilt the catalogue, and generated a fresh reservation on 8f7a316 rather than replaying the stale event.

## Derivation and countercheck

Telescope a periodic word of unit increments to get an affine count at every repeated block boundary, starting at an arbitrary nonnegative rational offset. The previously checked rigidity forces the exact block alignment, hence 125P=88k, where P is the period and k the integer round count per period. The small native identity 88·27=1+125·19 gives P=88(27P−19k); show the difference is nonnegative using constructive path order before taking the native path difference. Thus a positive period smaller than 88 cannot occur. For the deterministic-state assertion, equality of two states forces equal future states and outputs; shift the origin to the earlier occurrence to obtain a forbidden shorter period. The argument does not assume reversibility, any form of state encoding, or decidability of equality on the state space.

The independent calculation tests every candidate period from 1 through 176 on 250 rational start offsets and tests distinct output futures from each of the 88 phases. It uses exact rational floor arithmetic rather than the Lean proof or an approximate oscillator.

## Primary sources

Project primary source: Paper H CLOCKS.md §1 for the reference chord and comparison prescription, https://github.com/antaris82/CNNA-Research/blob/8f7a316a7c796c22548476b4f768b70676e4c594/knowledge/reports/PAPER_H/CLOCKS.md. For the common-future distinction in deterministic systems, A. Nerode (1958), Linear Automaton Transformations, pp. 541–544, DOI 10.1090/S0002-9939-1958-0135681-9, p. 543 state equivalence in the indexed original text. The candidate proves the particular distinction directly, without invoking an imported automata theorem or asserting novelty of the general technique.

## Implementation and build evidence

ChordFiveMinimal.lean is isolated and native. Key endpoints: every_period_multiple, no_short_period, actual_cycle_period, and different_cycle_phases_different_states. replay.txt verifies the exact support files, builds pinned native dependencies, recompiles all support files and candidate, replays with leanchecker, enumerates every candidate-module constant with a temporary external axiom audit, and runs an exact-arithmetic control. See build.log, axioms.log and control.log. No traditional Nat/Int/Rat/Fin arithmetic in the candidate, no new axioms or relaxation.

## Result and remaining obligations

Partial CL-209: native exact minimum period and state lower bound for the selected fixed unit cadence, valid even after a warm-up. It does not show that an available Ω response implements the 88 states, or that nonrational chord arities are formally classified. The global limit and covariance remain existing open CL-209 requirements; the more general settings are not silently promoted to new proof obligations.

## Integration and paper placement

Paper H, CLOCKS.md §§1–2, next to the positive arity-five cycle and distinguishability under arbitrary subdivisions. Integrate with independently reviewed support modules. The result is a discrete obstruction for exact readout of a supplied comparison schedule, not a derivation of physical time or a general limit on Ω memory.
