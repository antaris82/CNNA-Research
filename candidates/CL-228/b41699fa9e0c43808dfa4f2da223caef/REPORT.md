## Statement and scope

CL-228, Paper H, reservation `a6492829bd8f28c54722adc789d8a2f20f01b78e` (parent `88c03bd858dcd69c4b61cc0c1fd7113e7d5d307e`), Lean 4.35.0. On the actual named Ω energy completion for the joined 2→3→9 stars, let T,S be the completed triples, M=(T+S)/2 the retained projection, C=(T−S)/2 the signed contrast, and d the native Haar energy metric. Check the memory and period claims of MEMORY.md. New: the return radius d(x,Mx) has square Energy(Cx). Any enlarged trajectory approximating the initial and later reduced readings within errors η₀,ηₙ and using an L-Lipschitz fixed read satisfies d(x,Mx) ≤ η₀+L d_outer(initial, later)+ηₙ at every positive step. Exact readout gives the corresponding zero-error inequality. A full return with an exact initial read, even without Lipschitz control, incurs exactly the radius in readout error. The radius is one on the actual joined probe.

## Reuse and dependencies

The order and source digests of the transitive unsealed drafts are in `support.tsv`. `LocalStar.Rootless.ContrastMemory.steps_keep`, `.steps_after`, `.C_square`, `.split_pair`, `.recover`, `.image_exact`, `.memory_required`, `.memory_on_kernel` and `.no_energy_decoder` verify retention, information and pairing obligations. `.lift_pair`, `.lift_square`, `.alternating`, `.stable_throughout` and `.no_periodic_lift` verify the reversible two-register step and the exact periodicity obstruction for all reduced iterates including zero. The new `ContrastReturnBound` reuses `.MC`, `.erased_kernel`, `.reduced_run`, the native squared-distance identity and `r87C_haarDist_triangle`. The inventory found the qualitative no-return theorem and separate delay dilations, not this quantitative return/error tradeoff for the actual joined contrast.

## Derivation and countercheck

By C²x=x−Mx, the squared Haar distance equals Energy(C(Cx)). But Cx is in ker M and C restricts to a pairing-preserving involution on that kernel, so this is Energy(Cx). On the actual probe y+z the contrast is −y, with energy one. Every positive iterate of M is M by idempotence. With a fixed observation the distance between its initial and late outputs is controlled by its Lipschitz bound on the enlarged return distance. Applying the triangle inequality at both approximate endpoints gives the estimate without assuming that the observer is linear, or that the enlarged update itself is isometric. Conversely for the specific reversible lift U, its second iterate returns the whole pair exactly to (x,0). Its first register then reads x rather than M²x=Mx, so the positive-step readout error is exactly d(x,Mx). A reversible one-step realization is not a permanent realization of the projected dynamics.

`control.py` checks 62,750 rational split, energy, involution and discrepancy identities on a finite comparison model, and 625 scalar triangle comparisons with a midpoint equality fixture. These are controls, not claimed Ω realizations. On the actual joined probe the exact-return discrepancy is kernel-checked to be one. No absolute bit count, aperiodic implementation or physical memory mechanism is deduced.

## Primary sources

Béla Sz.-Nagy, *Sur les contractions de l’espace de Hilbert*, Acta Sci. Math. (Szeged) 15 (1953), 87–92, [original article](https://real.mtak.hu/212287/1/math_015_087-092.pdf). Checked Theorem I, p. 88: one unitary on an enlarged Hilbert space reproduces all nonnegative powers of a contraction by orthogonal compression. This comparison clarifies why an involution that implements one compressed step does not implement all powers. The candidate neither imports the classical construction nor asserts nonexistence of aperiodic unitary dilations.

## Implementation and build evidence

`ContrastReturnBound.lean` supplies the extra estimates. Run `bash /path/to/candidate/replay.txt` from the exact reservation worktree with pinned Lean 4.35.0 on PATH. The script verifies registered dependencies and pinned draft digests, elaborates the drafts and candidate in a disposable directory, replays the kernel with `leanchecker -v`, scans all constants in those modules in a temporary unregistered probe, and runs the separate rational controls. `claim-gate.log` is the recorded pre-publication gate of the distinct reservation, not the proof build.


The isolated build, kernel replay and exact controls exited 0 with zero warnings. Audited 1067 constants, including 40 in the new module. Every axiom list is a subset of [propext, Quot.sound]. The raw rows are in axioms.log.

## Result and remaining obligations

Candidate-ready for the exact CL-228 scope, plus a quantitative necessary condition for approximate returns. Named reversibility is a one-step protocol with a blank register; the proof does not add a schedule, outcome, dissipation mechanism or physical arrow of time. Aperiodic realization and estimates without observation control are not asserted in this task. No new required child obligation was found. Independent verification and integration are outstanding.

## Integration and paper placement

Attach to the reversible protocol and limits subsection of Paper H, MEMORY.md. Reuse the pinned native closure in dependency order, checking any previous registrations for exact declaration identity. No active source, registry, exporter or catalogue row was changed by the candidate.
