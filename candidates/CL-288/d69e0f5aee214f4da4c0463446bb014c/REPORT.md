# CL-288: Native first-event decision on the two-channel Ω outlet

## Statement and scope

Claim d69e0f5aee214f4da4c0463446bb014c, claim basis 34135dbaba738764eb66abf085da29b2e104d81b, replay source 507b074cb0b53946b647ac9a78439472ce12a9a1, Lean 4.35.0. The discrete sharp-threshold, bounded first-event search and logical-strength clauses are discharged by the existing TreeN study. The real bridge proves that a positive signed terminal separation and convergence of the reserve to zero imply finite robust detection on that side (the swapped version gives the other side). It then derives, rather than assumes, a positive terminal gap on the prescribed native sibling-beat family, and proves robust strict majority under LongWindow refinement, including a constructive cubic schedule.

## Reuse and dependencies

`FirstEventTreeN.lean` (not the old Nat comparison): `universal_read_iff`, `Ledger.first_event`, `event_decision_iff_lpo`, `event_extraction_iff_mp`, `scale_lock`, and `split_twice_obstruction` already cover the discrete scope. No duplicate proof. `JointStep.sampling` identifies the actual protected pulse account, not an independent simulated ledger. The Paper F source-note study `NativeEventWindowDraft` supplies the sibling-denominator identity and refined half-majority; `Phase3_0250.CL160NativeOutletLimit` supplies the native tail, moment, and long-window results. The old note imports are rebound to the canonical Phase3_0250 sampling and outlet modules to avoid importing duplicate definitions. Source pins list the contributing original files.

## Derivation and countercheck

Proof authors: ChatGPT (existing TreeN study, JointStep and Paper F precursor chain) and Dot (TerminalTail, actual ledger bridge, identity and derived gap, refinements and negative control). Claude's technical note is review, not proof authorship. `derived_terminal_gap` gives the exact gap `limitMoment.2 = ofQ (twoQ*fifthQ)` (2/5). The budget identifies strict half-majority with a signed lead greater than the entire reserve. This implies robustness for every nonnegative allocation of the reserve, including unattainable allocations; no reachable-outcome selector is assumed. For the same outlet with identity phase, `nonzero_balanced_no_lock` proves a strictly positive recorded channel and no strict lead at every positive prefix. Positivity of emitted energy alone therefore cannot imply a positive terminal gap.

## Primary sources

The checked primary mathematical sources for the concrete Ω dynamics are the pinned repository lean declarations above. The logical comparison uses the definitions (\mathrm{LPO}) and (\mathrm{MP}) as formalized in the pinned `FirstEventTreeN.lean`; both reductions are rechecked via their exact native endpoints. No claims about detector experiments, completeness of an external literature comparison, or publication priority are made.

## Implementation and build evidence

New modules: `TerminalTail.lean`, `OmegaTerminalDecision.lean`. `replay.txt` describes the exact stock dependencies and import rebinds. Support uses pinned bytes from the claim basis and replay source. `build.log`, `axioms.log` and `kernel.log` record the actual checks. The axiom collector is a separate probe outside the proof import graph. Initial attempts revealed a missing stock cache for the counter and a duplicate import of the older sampling draft beside its canonical copy. The missing registered modules were rebuilt; only the draft import lines were rebound; the canonical tree was not modified.

## Result and remaining obligations

Ready for independent review of the stated CL-288 scope. The special sibling phase and LongWindow refinement are explicit hypotheses of the physical example, not an intrinsic choice induced on all Ω orbits. The discrete reductions say what is needed on unrestricted unit-budget ledgers; the constructive real theorem requires signed positive separation plus returned tail control. Neither proves a physical indivisible booking unit, single physical outcome, nor a first instant in continuous time. The existing broader detector-selection/MI duties remain separate.

## Integration and paper placement

Paper B carries the discrete logical boundaries; Paper F/H may cross-reference the protected readouts, response refinement and its limitation. Reuse the existing TreeN statements once. Integrate only after the unsealed sibling-window sources and their canonical import bindings are independently checked; the candidate does not add production modules or change the registry.
