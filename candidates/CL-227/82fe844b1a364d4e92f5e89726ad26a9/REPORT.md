## Statement and scope

CL-227, Paper H, reservation `87497fa630318e7f096095f3959d10f04222a6f8` (parent `aae0e322f359089794ea8149bf5ebed837d8e6f1`), Lean 4.35.0. Use the actual joined Ω stars of arities 2→3→9, either admitted binary child, one named real energy completion, and one fixed comparison pin. Check the erased packet, recovered signed parent reading −1/32, equal-energy and real-sign obstructions, lack of single-turn commutation on that packet, and the two-read recurrence for each fixed turn on every input. The new child witness formalizes the previously analytical equal-energy and sign-robust corollary: no function of the current retained vector and the total input energy predicts the next child reading on all inputs, even allowing a separate overall sign for each input. A quantitative corollary bounds every oriented one-read predictor from below by one quarter of the squared energy distance of these two actual child outputs.

## Reuse and dependencies

The exact draft closure is pinned and ordered in `support.tsv`. `LocalStar.Rootless.Interleave.erased`, `.recovered`, `.calibrated`, `.interleaving`, `.no_phase_update` prove the parent case. `LocalStar.Rootless.RetainedClock.upper_update`, `.lower_update`, `.tracks` replay the two-read recurrence; each step uses its turn's prescribed projection, not the other's. `LocalStar.Rootless.ReverseRead.erased`, `.negative`, `.recovered`, `.no_update` give the distinct child packet and compare it with zero only. Source and candidate inventory distinguish this from CL-217 (fixed Response pair), CL-221 (two ternary phases) and CL-225 (single-parent read minimax); none is the sign-robust child comparison using the joint retained mean on the actual joined carrier. The newly proved comparison was stated analytically in REVERSE.md.

## Derivation and countercheck

Let M be the retained mean, e the existing ReverseRead.lost packet, W the child turn, and z the common retained unit reference. The parent triple sends e to −e and fixes z. Pair preservation gives B(z,e)=−B(z,e)=0. Thus the packets z±e have identical energy and the same retained input z. The child turn fixes z, is additive and preserves negation, so the two next reads are z±MW(e). Since MW(e) is nonzero on this carrier, the outputs are different. Neither can be the negative of the other: both have pairing 1 with z by self-adjoint retention and child-turn pairing preservation. For any proposed one-read prediction b the two preparations produce the same b; the squared-distance triangle estimate gives D(y₊,y₋)≤2D(y₊,b)+2D(y₋,b), which gives the oriented error lower bound without continuity or linearity of the predictor. This bound is for that witnessed pair, not a computed global minimax. The sign obstruction is exact, not a sign-invariant metric lower bound.

From two consecutive retained vectors r,s, the stock map sends the pair to (s,M(2WQs−(2Qr−r))) and `tracks` compares every iterate with the unchanged full-state orbit. The upper case takes Q=E₀ and the lower case Q=I−E₀. Thus two reads suffice and one is insufficient even with the scalar energy datum. This is future-output prediction, not state recovery, not a lower bound in bits of memory, and not a switching law.

The byte-identical pinned stock Python control covers an eight-dimensional rational Gram comparison, not an invariant-subspace assertion. Actual replay obtained 396 correct predicted pairs per turn (792 total), the negative control of wrong projections (40 and 37 failures), parent packet amplitude −1/32, equal parent energies 3/2 and the child witness. Its switch checks are stock finite controls only; the general switch theorem belongs to CL-234.

## Primary sources

R. E. Kalman, *On the General Theory of Control Systems*, Proceedings of the First IFAC Congress, Moscow (1960), pp. 481–492, [original paper](https://www.control.utoronto.ca/~broucke/ece557f/kalman.pdf#page=7). Read §6, pp. 486–487, where observability is cast as recovering state functionals from output over a finite time window. Here only future retained outputs are recovered, not every state functional; the exact count and the two real-sign obstructions depend on the actual Ω stars. No generic finite-dimensional state-reconstruction theorem is used.

## Implementation and build evidence

`ChildReadObstruction.lean` contains the new child proof. Run `bash /path/to/candidate/replay.txt` from the exact reservation worktree with pinned Lean 4.35.0 on PATH. It verifies the hashes, builds registered dependencies, compiles all support and candidate modules in isolation, runs `leanchecker -v`, scans all constants in those modules in a temporary unregistered probe, and reruns the pinned stock control. `control-source.txt` pins the unchanged Python control copied into the package. `claim-gate.log` is the recorded pre-publication gate of the separate reservation, not the mathematical build. Raw outputs accompany this report.


The isolated build, kernel replay and exact controls exited 0 with zero warnings. Audited 1655 constants, including 56 in the new module. Every axiom list is a subset of [propext, Quot.sound]. The raw rows are in axioms.log.

## Result and remaining obligations

Candidate-ready for the exact CL-227 scope. The equal-energy child sign obstruction is now native rather than a prose corollary. Do not infer a comparison under arbitrary switching, restoration of lost state, irreversible evolution, or physical time. CL-234 already records the switching problem; no new required child obligation was found. Independent verification and integration are outstanding.

## Integration and paper placement

Attach to Paper H reactivation, after the child witness and before the fixed-turn two-read recurrence. Register only the exact pinned native closure in dependency order, checking any previous integrations for exact declaration identity. This candidate modifies no active source, registry, exporter or catalogue row.
