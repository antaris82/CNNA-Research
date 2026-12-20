# CL-238: fixed-trace Schur conflict and conditional alternating order

## Statement and scope

Claim `8be0ba2ad862439eab68d6e4c561ad9d`. Pre-claim main `ec7cb78e844a45ac783fab1dddd9bf5fa88501df`; replay `e3b0a4cc0d34c5cad51dce7f8db3c665e5c9f897`; Lean 4.35.0. Let L,R be nonempty native trace lists with sizes n,m, means u,v and separate minimum side energies V_L,V_R. Keep the traces fixed and count the link between free centers exactly once. The coupled energy at x,y consists of the two star terms plus the link term. For fixed trace data the minimum is V_L+V_R+(u−v)²/(1+1/n+1/m), attained only at the two Schur centers X,Y. The extra cost is positive iff the means differ. Each allowed step minimizes one coordinate exactly, leaving the other fixed. From (u,v) with unequal means, the greater-gain policy permits exactly the schedules with left first iff n≤m or right first iff m≤n, followed by strict alternation. Either first side is admitted at equal counts. Requiring only strict decrease, rather than maximal gain, admits either first side even at unequal counts; it still forces alternation thereafter. With coincident means every path is stationary regardless of the labels in the schedule.

## Reuse and dependencies

The pinned two-file support is listed in `support.tsv`. Primary stock: `LocalStar.Rootless.JoinedSchur.primitive` is the actual finite marked-star energy equality for this trace model, not an unrelated surrogate. `JoinedSchur.minimal/unique/return_error/gain_bounds` cover optimization and the two-step error on a fixed pair. `LocalStar.Rootless.SchurConflict.gap_identity/gap_positive/left_drop/right_drop/tie_example/schedule_iff/either_start` prove the existing core tests. CL-224 studies the contraction rate rather than a schedule classification. CL-237 studies reversible Response-turn words, a different dynamics. No general law for all Ω transitions is assumed.

## Derivation and countercheck

Proof authors: ChatGPT and Dot. ChatGPT's `selection/JoinedSchurDraft.lean` supplies the exact marked-star minimizer; `frustration/SchurConflictDraft.lean` and the derivation in `frustration/SCHUR.md` entered at `48d61d2d044844c3ef486887dac4d04d940f2f2e`. Dot authored the separate endpoint binding, the exact count criterion and the distinction between strict descent and maximal gain, the equal-mean stationary test, and the isolated replay and controls. This is not an independent review decision.

Completing the coupled quadratic yields the minimum and its equality cases. Completing the square in either coordinate gives the old energy = new energy + weighted squared residual. For unequal means at the initial state, both residuals are nonzero and the gains are the common squared mean difference divided by 1+n and 1+m, respectively. After updating a coordinate its own residual becomes zero. The opposite residual is then positive: injectivity and the initial separation from both coordinates of the optimum preclude balance at a finite update. This gives the two policy equivalences. For equal means the initial state is already fixed by both coordinate updates.

The independent rational control uses varying nonconstant trace lists (so within-star variances need not vanish), all pairs of list sizes 1 through 4, five rational means on either side, and every Boolean prefix of lengths zero through five. It compares energies directly by summing edge squares. It checks the closed gap and both gain identities, two distinct scheduling policies and stationary equal means. It is not the proof of all schedules or of a limit.

## Primary sources

J. M. Ortega and W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several Variables*, §8.1, pp. 240–278, [publisher chapter and accessible §8.1 excerpt](https://doi.org/10.1137/1.9780898719468.ch8). Checked the positive definite quadratic and its unique global stationary minimizer. That argument provides a classical comparison for optimization, not the native identification of the three marked-star energy terms or the exact two-policy classification derived here. E. V. Haynsworth's 1968 inertia article is historical background, not used as evidence; the publisher full text could not be checked in this run.

## Implementation and build evidence

Run with the pinned Lean and Lake on PATH in the isolated claim checkout: `bash <candidate directory>/replay.txt`. This checks the two exact support digests, builds the three registered prerequisites, compiles the supports and `SchurSchedule.lean`, runs `leanchecker -v SchurSchedule`, enumerates all constants from the three scoped modules including private and generated declarations using a temporary unregistered probe, and runs the separate rational control. `build.log` and `axioms.log` contain the actual output. The temporary probe is not part of the production graph.

## Result and remaining obligations

Solved at the specified finite fixed-trace scope, awaiting independent review. Exact gain selection adds a first-move preference which strict decrease alone does not impose. Neither policy is derived as autonomous scheduling; neither provides a time unit, a reversible primitive execution, or a detector event. The finite two-center result does not give a common growing-arity limit or a global section; CL-239 and CL-240 already cover the nearby distinct questions. No new blocking child is needed for CL-238.

## Integration and paper placement

Place under Paper H, frustration: three distinct local energy demands, then conditional fixed-trace relaxation. Register or reuse the two exact support modules in dependency order, preserving the accepted source identities and existing integrations. Register any final release only through the authenticated host gate and independently verified receipt. This is a finite Response energy result, not a physical metric or time on the bare tree.
