## Statement and scope

CL-213 successor follow-up CR-dot-9ff1d87b698045a3964ee1f93d53bbbc, claim 36ea2899120d4048bc4bc0e182ed3c93. Reservation base a3cb8351447ca058c3762bd2b7f2593c16ffb4e0, build source ddf686e055e021eab2fbe247b61c8194f910ec69 (tree aa560de073dbb862eb4d95a36a07992153efe242). Native Lean 4.35.0 proves conditional clearance-to-energy and denominator propagation for products of rational finite coordinate matrices. The explicit actual two-clock error formula in TwoClockBudget.md is analytical (positive lower bound); it is not a Lean theorem.

## Reuse and dependencies

Direct sealed import FiniteSuccessorFloor (candidate a42be78c). It already gives positivity for any finite alphabet and fixed budget by enumerating words, without a rate. ActualRegisterSeed shows every actual raw edge read is rational but supplies no word-budget denominator bound. The sealed 7d7d344c approximation enables complete clock blocks and their inverses without bounding costs. NativeSquareDescent supplies ordered denominator facts, not an energy bound. The new main endpoints are grid_coord_word, residual_cleared_square and actual_cleared_weighted_floor. Sources are pinned separately in support.tsv.

## Derivation and countercheck

Dot is the sole author of the new proofs and the inherited sealed import. Given nonzero D and D·residual = ofZ z, the existing nonsquare obstruction implies z ≠ 0. Native discrete order gives z² ≥ 1 and the actual edge read gives the energy bound. For a matrix whose entries all clear on grid K, a multiplication moves a vector on grid D to K·D by termwise grid products and exact finite sums; induct over the word. TwoClockBudget.md binds that idea analytically to the actual unnormalized four-mode frame and two actual Ω clock blocks. The exact rational control independently composes the four reflections restricted to each generator's invariant plane, restores the perpendicular component, compares the polynomial update, verifies its norm, clears the residual and checks the integer floor. Controls cover 9,207 signed word prefixes, widths 2 through 28, lengths 0 through 4, including the empty word. Exhaustive here only on the stated ranges.

## Primary sources

In-repository CLOCK §1 (whole-carrier rotations and unchanged perpendicular space), TRANSPORT §2 (Gram overlaps), SuccessorSupport.detail_read, and the sealed native nonsquare/energy dependency chain, all pinned in support.tsv. No external premise or physics claim is necessary.

## Implementation and build evidence

Use the previous FiniteSuccessorFloor sealed replay, pinned by its MANIFEST and support.tsv (the transitive ActualSuccessorSquareGlue replay script is described there), then compile FiniteSuccessorFloor and the new standalone file with that Lean import path. In this run the unchanged base proof/dependencies were reused from that successful replay, not rebuilt from scratch. Build commands: lean -o SuccessorDenominatorFloor.olean SuccessorDenominatorFloor.lean; leanchecker -v SuccessorDenominatorFloor. A separate temporary import-Lean probe walked the entire new module environment, including private names. See build.log and axioms.log. Controls: python3 two_clock_budget_control.py.

## Result and remaining obligations

Partial; exact lower bound analytically for concatenations of the two complete adjacent clocks and reverses. No upper length bound, no sharpness, no bound covering arbitrary elementary interleavings, and no Lean binding of the four-mode actual coefficient update to the generic theorem. The general native register embeds the needed rational reads but its denominator growth remains open. No new task duplicates this active follow-up.

## Integration and paper placement

Paper H, after the exact successor obstruction and fixed-budget floor and before costed approximation. Isolated candidate; no production module or catalogue change and no physical-time interpretation.
