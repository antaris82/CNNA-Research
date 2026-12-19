## Statement and scope

CL-209, claim 37f1c83066f54129a3b6d50cade67f85. Baseline feb7fcfdc39aaf97e1d90388e672a25274fd5995; isolated event-only replay a1e1f7c70c0294906df642190fd02e4a9d2d9e81 (tree 29d6674fdc1da99da78c120751a01fc94c59a3a9), Lean 4.35.0. If a nonnegative rational block duration equals an integer multiple of an actual R249 reference chord, it translates the exact chord sample count by the corresponding whole number of native rounds at every nonnegative rational offset.

At actual arity 5 (native index 3), the native reference chord is exactly the embedded rational 88/125. At every rational start offset at or above zero, 88 unit blocks therefore contain exactly 125 rounds. Each unit block contributes one or two rounds, and the same output repeats 88 blocks later. The native count of second rounds in each such 88-block cycle is exactly 37, not merely an expected frequency. The count, increment and extra-count statements concern the already defined comparison sampler on the actual R249 chord.

## Reuse and dependencies

The exact sealed support sources and hashes are in support.tsv. Reuse ff_foil_adjacent_native_lambda, RationalChordSampler.chord_square, sample_until_not_next, and the native arithmetic casts. ChordCountComposition gives sample carry, read_add and read_mono; ChordPartitionMemory defines the cumulative increment and proves its exact count identity. ChordCadenceDrift gives the scaled read identity and previously established rigidity; its positive conclusion begins at zero, whereas aligned_shift treats arbitrary offsets. The stock and Paper H draft scan did not find the native arity-five positive cycle or the exact general offset translation. No already sealed candidate is modified.

## Derivation and countercheck

Translate both sides of the stock half-open sampling certificate by a whole read, then cancel the added term when excluding the next read. Uniqueness follows from monotonicity of the indexed reads. In native arity five the two numerator factors for the Chord-square calculation are 4 and 121 over the same denominator 125, by the actual adjacent-angle formula and the identities 125=4+11² and 4=2². The positive square root is identified by nonnegative squared-order reflection, not an injected classical real operation. Hence 88 rational units exactly advance 125 rounds at any offset. A unit interval at zero reads one round by native comparisons; at an arbitrary offset the previous two-interval carry result gives one or two. Summing the second-round indicators and using the general exact increment identity gives 125−88=37. These counts use native paths and no ordinary Lean numeric literals or Nat/Int/Rat implementation.

The independent program uses exact rational squares and integer floor arithmetic on 500 nonnegative rational offsets. It checks offset and phase-period identities and both per-block output classes over successive periods. The arithmetic computations are separately logged rather than used as the Lean proof.

## Primary sources

Project primary source: Paper H CLOCKS.md §1 (actual distance chord, adjacent-angle formula, common reference count) and §2 (actual primitive rounds), at https://github.com/antaris82/CNNA-Research/blob/feb7fcfdc39aaf97e1d90388e672a25274fd5995/knowledge/reports/PAPER_H/CLOCKS.md. In particular the count is prescribed, not internally selected. The finite translation identity is shown directly rather than invoking a result about asymptotic rotation or detector physics.

## Implementation and build evidence

ChordFiveCycle.lean is isolated and native. Key endpoints: aligned_shift, tick_exact, exact_cycle_at_any_offset, repeated_cycle_at_any_offset, offset_unit_increment_repeats, unit_increment_one_or_two, and exact_extra_count. replay.txt verifies the sealed support source hashes, builds pinned dependencies, recompiles supports and the candidate, runs leanchecker, enumerates every candidate-module constant via an external temporary Lean.collectAxioms probe, and executes the rational controls. See build.log, axioms.log and control.log. No production source, import registration, or audit rule was changed.

## Result and remaining obligations

Partial CL-209: native exact positive rational arity-five cycle and arbitrary-offset alignment. The result gives a prescribed periodic sequence of integer counts, not a phase threshold reading it or a Response automaton selecting its clock. Minimality of a finite-state implementation and uniqueness of rational arity across all arities are not claimed as newly formalized. The existing common continuity and covariance requirements remain open. No duplicate child obligation is created.

## Integration and paper placement

Paper H, CLOCKS.md §§1–2, following the finite carry and fixed-cadence rigidity. Place the arity-five positive control beside the finite-state no-go for arbitrary subdivisions. Reference the phase-threshold failure only as a separate analytical negative control, not an endpoint of this candidate. Supporting modules must be integrated within an independently reviewed compatible scope.
