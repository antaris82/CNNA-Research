## Statement and scope

CL-234, Paper H, Lean 4.35.0. Reservation `47003d925c83a97eaf95d1b95d1d2a4eb959799a`, parent `9349c496bbff19a02a2dfb5fc6e680f1c22ea4b4`. Work on the actual joined-star Ω energy carrier at a fixed pin with the same selected child. Let A and B be the individual parent and child turns, and M the retained vector read. Verify that even the entire child-only record plus total preparation energy cannot predict the parent read after any prescribed waiting count, even up to sign. Verify that three successive reads including both turn types determine all later readings of any common finite continuation. New: each switched triple characterizes equality for **all** finite words starting already at the original preparation. The two switching orders define the same equivalence of preparations.

## Reuse and dependencies

The exact draft closure is pinned and ordered in `support.tsv`. `LocalStar.Rootless.Switch.states`, `.invisible` and `.no_prediction` supply the all-delay witness by swapping two preparations; `Interleave.equal_energy`, `.distinct` and `.not_opposite` pin the distinction. `DoubleDark.upper` and `.lower` reduce one turn to its triple on a vector dark on two consecutive reads of that turn. `Alternate.upper`, `.lower` and `.future` establish invariance and equality along continuations; `.parent_child` and `.child_parent` start those continuations after the observed switch. CL-217/227 concern two reads under one fixed turn. The original switched-triple results alone assert a forward implication at the end of the tested prefix, not an equivalence at its origin.

## Derivation and countercheck

Write d=x−y. For parent then child, equal reads at the three stages imply that A d is dark for the test functionals M, MA and MB: the repeated parent read vanishes by `Alternate.first_two`. The two-read return relation on d gives A²d=d, derived from `DoubleDark.upper` at d and Ad plus the involution of A³. The invariant kernel therefore contains d itself. The child-first case uses the corresponding B² relation. Kernel invariance gives equality for any common test word, including the empty word, from the original preparations. Conversely, testing all words includes the two particular prefixes of either switched triple. This is equality of observability classes, not equality of record triples with the order erased and not an inverse recovering the entire state.

The stock no-prediction proof uses the actual preparations z±r. Waiting under B cannot distinguish them: it only interchanges them, preserving common data. The parent test exposes the hidden difference for either parity. Independent exact rational comparison controls use a four-coordinate surrogate with noncommuting turns, an invisible nonzero difference, and the same pattern of delayed distinction. They test the equivalence on finitely many surrogate words; the Lean candidate establishes the arbitrary-word result on the actual carrier.

## Primary sources

R. E. Kalman, *On the General Theory of Control Systems*, Proc. 1st IFAC World Congress (1960), 491–502, [DOI](https://doi.org/10.1016/S1474-6670(17)70094-8), [original paper scan](https://www.control.utoronto.ca/~broucke/ece557f/kalman.pdf). Checked Section 6, which formulates reconstruction of unmeasured state variables from observations. Here the claim is weaker than full state observability and pertains to two switching operators: indistinguishable states remain possible, but three switched reads determine the equivalence relevant to future observations. No Kalman rank theorem or stochastic observation model is used.

## Implementation and build evidence

Run `bash /path/to/candidate/replay.txt` from the exact reservation worktree using Lean 4.35.0. The replay verifies draft hashes, builds registered dependencies, elaborates drafts and the isolated candidate, runs `leanchecker -v`, scans all constants in those modules in a temporary unregistered probe, and runs an exact rational control. `claim-gate.log` is the gate of the separate reservation, not the proof build.

Isolated build, kernel replay and exact controls exited 0 with zero warnings. Audited 1738 constants (34 in the new candidate module); every axiom list is a subset of [propext, Quot.sound]. The control ran 390,625 exact rational comparisons plus 40 delayed switches and an invisible nonzero difference.

## Result and remaining obligations

Candidate evidence for the exact CL-234 scope. No claim is made about approximate observation, choosing a switch, deriving a physical duration per turn, or selecting an exclusive measurement outcome. Growth to a third turn is not silently assumed; the adjacent three-star studies are already catalogued in Paper H. No newly required child task was found. Independent verification and integration are outstanding.

## Integration and paper placement

Place within Paper H reactivation, SWITCH.md, adjoining the proof on the named carrier. Reuse the pinned native closure in dependency order, checking any previous registrations for exact declaration identity. No active source, registry, exporter or catalogue row was changed by the candidate.
