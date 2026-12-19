## Statement and scope

CL-209, claim d65cab2297174859a2772973dc774334. Baseline c86a8007aba2b286295285d025a4e624a0184458; the event-only reservation ba54e1d2d86ccc22d50d11c65f7ae8d103489148 (tree b73761121c82fd297277d3d69c3e868fa1b9f71f) is the replay checkout. Lean 4.35.0. Let m_b(t) be the existing exact sample count with the actual R249 reference chord at any arity. The cumulative prescription stores the supplied rational prefix time t and emits the native difference m_b(t+u)−m_b(t). For any finite list of nonnegative rational durations the issued word is exactly the word for the difference between the two cumulative endpoints, and from zero exactly the word for the whole interval. This is equality of the ordered native primitive letters, not just of a read or a count.

For any actual arity and any finite list of possible states, no rule mapping the first rational duration to one covered state can exactly emit the next increment from only that state and the next rational duration on all nonnegative sub-tick prefixes and positive rational continuations. Specifically, for any two distinct ordered rational prefixes below the first chord tick, a *single* common positive rational suffix makes their required outputs exactly zero and one. Identical state would force identical outputs. No assumption of exact recovery of the elapsed absolute time as an output is made.

## Reuse and dependencies

RationalChordSampler.sample_mono, sample_until_not_next and ChordCountComposition.sum_exact_or_one_more, read_mono, and issued_add from prior sealed CL-209 packages. ParallelClockWord.issuedCuts binds the output to the actual four-reflection rounds. TreeN.diff and add_diff are stock primitive unary arithmetic; r172PositiveQ_sqrt certifies a positive square root of the native squared chord. TreeR.exists_rat_between and eps_le_eps provide the density witness and an infinite family below the chord. LocalStar.SComplex.pigeonhole_treeN is the stock constructive finite-list principle. The stock and Paper H draft scan found no partition word identity or arbitrary-input finite-list obstruction for this sampler; no earlier sealed source is modified.

## Derivation and countercheck

Monotonicity removes the truncation ambiguity in the count difference; exact identities telescope and the sealed word concatenation lemma lifts them to issued words. For the negative result, put the common suffix strictly between d−v and d−t for 0≤t<v<d. Then t+suffix is still below d while v+suffix crosses d. Each individual duration is below d, so the existing carry lemma gives exactly one, not an unspecified positive number, in the second continuation. Positive chord and rational density supply a positive rational q below d and a strictly decreasing dyadic family below q. Exactness makes the corresponding family of states injective; constructive finite-list pigeonhole implies false.

The independent control uses rational arithmetic and an integer square comparison, not any Lean computation result, and checks cumulative partitions and separating suffixes over actual arities 2 through 30. The positive witness stores a supplied exact rational prefix; it is not a finite-state implementation. The obstruction also holds at arity five for arbitrary subdivisions and does not rule out a restricted fixed input alphabet.

## Primary sources

Project primary source: Paper H CLOCKS.md §§1–2 and 4 (native chord, comparison count, primitive history and its scope); exact revision https://github.com/antaris82/CNNA-Research/blob/c86a8007aba2b286295285d025a4e624a0184458/knowledge/reports/PAPER_H/CLOCKS.md. For the general state-distinguishability idea, A. Nerode (1958), Linear Automaton Transformations, Proc. AMS 9(4), 541–544, DOI 10.1090/S0002-9939-1958-0135681-9, p. 543 (common continuations and state equivalence in the indexed original text); the publisher PDF could not be opened here. No imported general theorem or novelty claim: the source of the separator here is the actual completed R249 chord and its native sampler.

## Implementation and build evidence

ChordPartitionMemory.lean is isolated and native. Key endpoints: increment_exact, increment_compose, partition_word, partition_word_from_zero, separating_suffix, sub_tick_state_injective, and no_finite_sub_tick_register. replay.txt verifies the sealed support source hashes, compiles pinned native dependencies and the support files, replays the candidate with leanchecker, enumerates all candidate-module constants in an external temporary Lean.collectAxioms probe, and executes the rational controls. See build.log, axioms.log and control.log. No production source, audit rule, or import registration changed.

## Result and remaining obligations

Partial CL-209: exact partition-independent comparison words with cumulative rational memory, and a kernel-checked obstruction to exact finite memory with arbitrary rational subdivisions. No choice or real excluded middle used. The separately derived unique rational chord at arity five and the minimum fixed-cadence state count are not kernel claims of this package. The obstruction does not rule out a coherent or infinite-state register, a restricted cadence, or any differently defined Response clock. Common continuum limits and covariance remain existing CL-209 obligations; no duplicate follow-up is needed for the unclaimed generalizations.

## Integration and paper placement

Paper H, CLOCKS.md §§1–2, following the finite carry estimate; cross-reference the independence of autonomous time and durable detector readout in the CL-18 scope. Use the existing supporting sources in the same reviewed dependency scope. Do not equate exact bookkeeping with a dynamical origin for the register or identify the tree with the effective geometry.
