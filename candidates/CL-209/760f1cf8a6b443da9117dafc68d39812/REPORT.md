## Statement and scope

CL-209, claim 760f1cf8a6b443da9117dafc68d39812. Audit source 6d453a114aa12a9324ba7be950c63f0571de9bd2; isolated checkout ce0e983ff205a88f06f28a36657097ec4dbd2fa2 is its event-only child. Pinned Lean 4.35.0. On QStar and TreeN, compute the least nonnegative path count at or above x from its stock Archimedean bound, descending through the decidable rational order, without choice. For P>0 and e>0 set q=ceil(P/e). Then P/q≤e and 0≤e−P/q≤e²/P. Among positive path counts whose ratio does not overshoot e, q gives the largest realizable ratio. For 0<e<P, q has the actual admitted form r248Arity b. For n>1 and e²≤n with e>0, take P=n². Then one bound works over the whole frequency window: 0≤e−n²/q≤1/n and q²≥n³. The endpoint rescaledCount is exactly the native O6 ladder count j scaled by 1/n³. The finite growing-window bound is proved for every positive j satisfying the specified frequency-window inequality, including every such member of any finite list.

This is the rational arity assignment and one-sided absolute rate estimate used by the count-window comparison. It is not a kernel proof of the subsequent joint response-word approximation, signed positive-frequency choice, Hilbert-space strong limits, or continuous Lorentz representation.

## Reuse and dependencies

The native ingredients are the stock rational order, reciprocal and Archimedean bound; Phase3_0201.FoilO4GlobalClock gives the actual adjacent-sector arity domain and Phase3_0201.FoilO6LateralLadder gives ffO6LadderCount. Foundation LiftingPrinciples.floor_aux already gives a Prop-level unit-width bracket, but not the returned least upper path count with the specific error and actuality guarantees. Exact file-role and duplicate audit against production, reports/drafts and candidates: see STOCK.md. No outside draft is a dependency of FiniteCountEmbedding.lean. The two stock boost drafts were compiled separately against matching pinned support as audit evidence; no code from them was duplicated.

## Derivation and countercheck

In the bounded recursion, consult the predecessor of the search bound: descend if it still dominates x, otherwise the bound is the least dominating count. For x>0 this yields x≤q<x+1; if x is itself a path count the algorithm returns it unchanged. Taking x=P/e, the rate defect equals e(q−x)/q. It is nonnegative, at most e/q, and e/q≤e²/P because q≥x>0. Every lower-underestimating rate P/j has j≥q by the same least-count certificate. For P=n² and e²≤n, the upper bound becomes 1/n. Squaring P≤eq and using e²≤n gives n³≤q² by cancellation of n>0. The order proof works over the project's rational field, with no external rounding oracle or square roots. The original size choice j≤n² floor(n^1.5) gives e²≤n analytically; the theorem takes that resulting bound on the rational frequencies under test, not a primitive clock law. The exact Fraction controls use independent integer-division ceiling and cover exact divisibility, smallest admissible arity, next/previous ratios and boundary indices.

## Primary sources

Project Paper H, LIMITS.md §2 and CLOCKS.md §§1–2 at the source baseline, contain the stated frequency windows and the subsequent analytical parallel-response comparison: https://github.com/antaris82/CNNA-Research/blob/6d453a114aa12a9324ba7be950c63f0571de9bd2/knowledge/reports/PAPER_H/LIMITS.md . This candidate formalizes the finite rounding and rational inequalities of that primary project derivation only; it invokes no external approximation or spectral theorem. For the separate covariance context, read with Paper H/POINCARE.md and the stock comparisons recorded in STOCK.md, not as evidence of derived spacetime covariance.

## Implementation and build evidence

FiniteCountEmbedding.lean is unregistered. Targeted pinned Lake dependencies, module compilation and leanchecker replay were executed. There are fifteen endpoint axiom probes and an all-constants Lean.collectAxioms scan including private and generated declarations. full-build.log and build.log give commands and exits. stock-boost.log records the separate native draft recompilation; source-scan.log and independent exact-arithmetic controls are attached. No production modification, extra axioms, Mathlib, native_decide, or classical shortcut.

## Result and remaining obligations

Partial CL-209. Finite arity allocation, best underestimation, actual count scaling, growing window rate budget and growth of the assigned arities are proved. The remaining passage to actual joint response histories with quantitative phase error, and equivariant continuous spectra and boosts on a common derived carrier, is not asserted. Related obligations already exist under CL-207, CL-209/210 and follow-ups for moving probes and continuous rotation. No duplicate child entry.

## Integration and paper placement

Paper H, finite count embeddings in LIMITS §2. Place the arithmetic module upstream of any proof of the chosen simultaneous actual response history. Keep it separate from the proof of continuous clock covariance and from the two comparison mass shell models.
