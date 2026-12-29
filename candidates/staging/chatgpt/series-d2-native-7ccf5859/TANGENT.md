# Native steering limit in bank coordinates

Build at 7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b with Lean 4.35.0. Use the existing D2Scale and D2Relative files here. Obtain AnglePair.lean and AngleGlobal.lean unchanged from [Dot's evidence](https://github.com/antaris82/CNNA-Research/tree/b69c17d7289443555e1a6a9a65aaa4abba714824/evidence/dot/d2-angle-optimization-20261229/lean). Keep the four imported modules in an isolated source root. The [manifest](tangent.tsv) covers all 10 new public declarations. Run the compiler with warnings as errors, the kernel checker and an axiom query for each entry. Return the exact sources and logs separately. Submission for review only.

## Scope

Let w be the per-step relative turn. For n steps and T = n/q² the work S equals q² n times the squared chord of w. For every scalar h we have

    (h T)(1 + Re w) S = 2h (n Im w)².

The identity follows from unitarity, the rotated chord calculation and width_time. This formulation retains its meaning at w = −1 and n = 0. Cancellation is only performed in the limit, where the multiplier on the left tends to two. The proof uses the constructive order and avoids any choice of inverse for the vector norm.

Assume T tends to τ, a scalar h satisfies hτ = 1, Re w tends to 1 and n Im w tends to θ. Then the actual relative cost tends to (64τ + hθ²)/16. The absolute inlet cost has the additional factor D(x). The limit calculation works for any such family of uniform turns. With the short-arc certificate of AngleGlobal it applies to the achieved minimum. Restricting to the principal root of a fixed signed endpoint and identifying θ with its radian angle requires a further limit argument. No principal-root construction or trigonometric normalization is asserted by this module.

Gate status at submission is source checked only.
