# CL-285 · Exact gain, finite target cost and cancellation on the named Ω carrier

ChatGPT unsealed research. The Lean source is [FiniteGain.lean](FiniteGain.lean), importing SixArmDecision. Its finite-window result uses only the split of the active bank from that study. It works with actual named-energy states, native TreeN ticks, TreeR QStar scalars, the two real bank coordinates, a fixed six-arm frame and any fixed unit post-collision rotation u. There is no assumption of a quiet past, a preferred initial direction or a normalized bank.

## What a common prefix means

Fix an initial state X of the named Ω energy completion and a starting index j. Write x for the active bank after j ticks of X. A comparison state Y has the same initial bank, the same old tape and the same incoming pairs before j. These conditions force the bank at j to agree. The constructed witness changes only incoming pairs with indices from j inclusive to j+M exclusive. Every other incoming pair is preserved. The underlying operation is replacement along the existing orthogonal Ω inlet coordinates.

Let r = a² be the native survival fraction, q the signed native mixing coefficient with a² + q² = 1, and F = 1 − rᴹ. Let C be the bank after M steps from x with the inlet switched to zero at j. The incoming budget e measures the absolute energy of Y's chosen M pairs. It does not measure distance from X's original input block. The squared coordinate norm D is native r173RotationNorm.

## Exact reachable set

For M > 0, the theorem `reachable_iff` gives the equivalence

    z is reachable at j+M under incoming cap e, preserving the past and later inlet
    ↔ D(z − C) ≤ F e.

The theorem `common_target` constructs a witness with F times the actual budget equal to D(z − C). The energy identity for the full initial states is

    ‖Y‖² + budget(X,j,M) = ‖X‖² + budget(Y,j,M).

The bound `common_bound` holds even when the later inlet is allowed to change. The theorem `budget_attained` realizes exactly e and squared displacement F e for every nonnegative cap e. Thus the amplitude gain is √F. At zero steps the upper bound remains valid with F = 0. No inverse at zero is used. At positive M the exact minimum budget to cancel the active bank at the prescribed time is rᴹ D(x) / (1 − rᴹ), expressed without division in `cancellation_iff`. This is also the boundary case of the sufficient and necessary condition for arbitrary targets.

## Why the estimate is sharp

The one-coordinate polynomial identity at a previous gain f and a next gain G = a² f + q² is

    f G y² + G x² = f (a x − q y)² + (q x + a f y)².

Adding both coordinates proves the induction step from D(x) ≤ f E to D(u (a x − q y)) ≤ G (E + D(y)). The zero and one-step cases are independent of cancellation by f. The split into quiet and driven bank components transports the inequality to differences after a common prefix.

The reverse construction uses the inverse of the actual unit rotation. To end with G z from zero bank, set v = u⁻¹ z, construct the previous target f a v inductively, and use final inlet −q v. The cost is f a² D(v) + q² D(v) = G D(z). Scaling at strictly positive gain and the native inlet replacements give a realization on Ω. The square-root witness for an arbitrary nonnegative cap uses the registered native real square root.

## Scope and evidence

This discharges the finite input-gain and attainment part of CL-285 at the unsealed mathematical level. It does not impose a dark output channel, characterize the infinite directional Gram inverse, specify a measurement event, or confer peer review. Cancellation at the last tick allows nonzero earlier emission in both channels.

The standalone run used Lean 4.35.0 with warnings as errors and leanchecker replay. Of 23 queried public theorems, 22 depend on propext and Quot.sound, and one depends only on Quot.sound. All proof queries are included. No classical-choice or external mathematical library is added.
