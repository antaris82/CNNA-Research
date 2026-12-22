# CL-286 · Adjacent arities

The native Lean proof in `AdjacentBeat.lean` imports only `Phase3_0250.CL160NativeOutletLimit`. Generic arithmetic and limit lemmas are adapted from the project drafts `NativeSiblingBeatDraft` and `NativeBeatDenominatorDraft` in PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN.

Write P = b+2, t = 1/P, u = t√(1−t) and w(P) = √(1−u²) + iu. Then u² = (P−1)/P³. Nonnegative square-root uniqueness and the unit identity give w² = −cl104C + i cl104S, hence w⁴ = cl104A − i cl104Beta. Therefore q = (w(P) conjugate(w(P+1)))⁴ equals the actual CL104 rotor at b+1 times the conjugate rotor at b. See `exact_rotor_ratio`. Reversing this order conjugates the phase.

Rationalizing the roots gives P²(1−Re w) → 1/2 and P²(t−u) → 1/2. Their next-arity versions on the same scale have identical limits by multiplying by (P/(P+1))². Since P²(t−1/(P+1)) = P/(P+1), subtraction gives P²(w(P)−w(P+1)) → i. Multiplication by the conjugate and two factorizations of a difference of squares give P²(q−1) → 4i. With r = nativeOutletSurvival, `actual_denominator` proves P²(1−r q²) → 16−8i. The limiting moment is 16/(16−8i) = 4/5 + 2i/5. Thus `actual_registers` gives 7/10 and 3/10 for initial U and LongWindow, expressed in Lean via limitMoment. The geometric truncation error in the complex moment has exact modulus r^N times the infinite moment modulus, since |q|=1.

The same-arity sibling construction uses t and t√(1−2t). At P=2 its fourth-power phase has argument 2π/3. Here 0 < u(3) < u(2) < 1/2, so the adjacent argument lies strictly between 0 and 2π/3. Equal leading asymptotics do not identify these phases. This finite distinction and the numerical simplification above are written calculations. Choice of comparator, preparation and window remain assumptions. No physical probability interpretation follows.

The build with warnings fatal and leanchecker replay passed. See the attached 29 public theorem audits and hashes.

## Comparison with the fixed axis

For the unrotated readout, `FixedLimit.moving_initial_long_half` in the Paper H study gives 1/2 per register on a long window, even allowing a varying unit preparation. For U on the adjacent readout on the same window, the limiting changes relative to this baseline are exactly +1/5 and −1/5. This comparison combines two proved limits by ordinary subtraction. The 2/5 register difference is not uniform over all preparations. In complex notation a fixed preparation x = exp(iα) multiplies the second moment by x², so the limiting difference is (4 sin(2α) + 2 cos(2α))/5. Its sharp range is [−2/√5, 2/√5], including zero. Indeed x² ranges over the unit circle, and equality holds when (sin(2α),cos(2α)) is ±(2,1)/√5. This last optimization is an ordinary real calculation.
