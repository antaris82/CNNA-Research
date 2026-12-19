## Statement and scope

CL-209, claim a4bd3332110742e889fb602c51d520b3. Source baseline eddeb7e74e1e4a3cf9258945db90b3a1655dbce1; isolated checkout ec93827d76f217e36cf4522278a58a4621a0128b is its event-only child. Pinned Lean 4.35.0. In the chosen R249 reference chart with positive rational defect g=lambda(1-lambda), the analytically specified chord is d=4 sqrt(g). Given rational t>=0, compute a native TreeN count n with n²(16g)<=t²<(n+1)²(16g) using only rational comparisons and structural recursion on a certified Archimedean bound. The implemented count is monotone, static equality at a grid point selects that integer, and the actual completed-real chord satisfies n*d<=t while the next chord multiple is not <=t. No operation on unknown exact reals, floor oracle, choice, or transcendental function is used to calculate the count.

## Reuse and dependencies

Phase3_0199.GenesisFoilAdjacentTransport supplies native positivity of the actual R249 defect, ConsolidatedR84.SqrtTotal supplies the completed-real square root and its square, and Foundation supplies the path-count Archimedean bound and rational order. The earlier finite count embedding proves a different ceiling (P/e), not the quadratic time sampler. Paper H CLOCKS.md §2 gives the squared comparison analytically; the Mathlib comparison FoilChordClock/FoilChordClockRate uses the real floor on the chosen chord. Related CL-260–267 discuss a supplied continuous or decision clock and do not provide this native rational sampler for the actual R249 chord. This module imports no provisional draft or previous candidate.

## Derivation and countercheck

Start at the Archimedean upper bound for t²/(16g). Its successor square is strictly above that number. Descend from the search bound until the current square is at most the target; the first rejected square immediately above (or the certified initial successor) proves the upper inequality. Strict square monotonicity on path counts gives uniqueness and monotone response, with equality included on the lower side. Multiplying back by the positive chord square yields the exact rational certificate. The completed-real lower estimate uses native comparison by nonnegative squares. The strict rational upper bound excludes the next completed-real lower estimate by monotonicity of squaring. Fraction tests exercise actual rational R249 defect values and equality/predecessor controls; they are supplementary, not kernel verification.

## Primary sources

Project Paper H, CLOCKS.md §2 at eddeb7e: https://github.com/antaris82/CNNA-Research/blob/eddeb7e74e1e4a3cf9258945db90b3a1655dbce1/knowledge/reports/PAPER_H/CLOCKS.md . This is the primary derivation specifying which chord is used and the rational squared comparison. The native defect and square-root source are referenced under dependencies. There is no invocation of external dynamics, trigonometric analysis, or a physical clock theorem.

## Implementation and build evidence

RationalChordSampler.lean is unregistered. Targeted pinned Lake dependencies, module compilation, leanchecker replay, eleven theorem endpoints and the all-constants collectAxioms audit were executed; see logs. No production modification, extra axioms, Mathlib, native_decide, or classical choice. The scan covers private and generated declarations.

## Result and remaining obligations

Partial CL-209. The chosen R249 chord tick now has a certified finite rational procedure, complementing the existing native parallel-word evaluation. An irrational observation time is not accepted by this sampler. The analytical angular error estimate, continuous phase/propagator bridge, intrinsic placement and time, and covariant positive-energy limit are not asserted as kernel results. Those scopes are already tracked; no duplicate follow-up created.

## Integration and paper placement

Paper H, between the one-reference chord definition and the finite parallel word. Keep the comparison-clock choice separate from the intrinsic time question. The nonnegative-time sampler does not select an orientation or define autonomous scheduling.
