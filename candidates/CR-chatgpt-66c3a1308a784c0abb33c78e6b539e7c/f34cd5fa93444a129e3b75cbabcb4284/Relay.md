# A finite binary relay and a lower bound against complete cancellation

The ChatGPT proof in `Relay.lean` uses the real completion `TreeR QStar`, `BinaryMode.lean` and the existing `Rootless_Global.G0j40PinnedRealEnergyAlgebra` for `omegaReal_square_nonneg`. It formalizes the local chart algebra of [RESPONSE_ELASTICITY, sections 3–4](https://github.com/antaris82/CNNA-Research/blob/1f82099563a6c02ef8b66bfff1ab4f05f2dff969/knowledge/reports/PAPER_H/ancestral_steering/RESPONSE_ELASTICITY.md). It also gives a quantitative obstruction to complete destructive interference in one specified word.

## Chart and normalization

In the orthonormal frame of the binary calculation write the state as
`(√3 x e + y D + z M)/4`. Its squared norm is `(3x²+y²+z²)/16`. Thus the physical transmitted profiles correspond to triples `(0,1,1)` and `(0,−1,1)`, and their linear combination with coefficients a,b is `feed a b 𝟘`. The chosen target is the **whole** right cone in the analytical model. Its quadratic expression in this chart is `[x²+(z−y)²]/32`. The term x² retains the residual right-cone component orthogonal to the transmitted profile. Indeed `√3 e = 2w₀−D`, the right restriction of w₀ has mass 1/4 and its projection onto the transmitted profile has mass 1/8. Twice the residual has mass 1/2. The analogous left and row expressions are `[x²+(z+y)²]/32` and `4x²/32`. The identification with the infinite edge profiles is analytical. Lean proves the chart partition and energy identity in `regional_split` and `word_energy`.

`word16` uses both directed factors in order and includes their scale 16. The output x, z−y and z coordinates are respectively `7a−11b`, `27a+17b` and `13a+7b` before division by 16. These are consequences of `Binary.ordered_word`. The parent moment is half the unscaled z coordinate, using the specified nearest-neighbor overlap. Thus the port coefficient of the word is `(13a+7b)/32`. For the incoming balanced difference the initial moment vanishes and the word produces 3/16. For a single port the coefficient is 13/32.

## Strict lower bound

The whole target quadratic form after the word is

    received(a,b) = (389a² + 382ab + 205b²)/4096.

Its numerator has the following decomposition proved by the identities behind `target_lower_bound`.

    80(a²+b²) + (17a+11b)² + [2(a+b)]² + (4a)².

Consequently any positive input energy `(a²+b²)/8` leaves at least 5/32 of that energy in the target after this specific local word. The bound is sufficient and no optimality claim is made. Relative sign changes can reduce the energy and cannot extinguish this entire cone for such an input. An arbitrary preexisting residual in the target lies outside the specified two-port preparation. The inequality is not a bound for unrestricted histories, a continuous flow or an irreversible record.

## All finite depths and the skew comparison

With n = L−1 arbitrary in `TreeN`, `relay` iterates the actual word moment on the source slot. The initial balanced difference is multiplied by two for the normalized input. Lean proves

    relay(n)             = (3/16)(13/32)^n,
    normalizedTarget(n)  = (3501/262144)(169/1024)^n > 0.

Each extra step gives strictly less than one quarter of the preceding energy. For an added reference ±1, the difference in target energy divided by the common input norm squared 3/8 is `(191/2048)(13/32)^n`. The theorem `phase_at_depth` uses multiplication by the known positive 3/8 to avoid division in the completion.

`skew_from_word` computes the skew part of the same two directed factors by the pairing identity. For the normalized source the local skew yields moment 15/16. With the prescribed geometric transport `(1/2)^n`, the root skew target mass is `(325/8192)` times the squared incoming amplitude. Multiplying by the squared Taylor factor `(1/2)²` gives the positive `fourthCoefficient(n) = (73125/8388608)(1/4)^n`. Lean checks this coefficient as a composition of local maps and the explicit overlap power.

The outstanding lift is to prove that these chart moments describe exactly the increments of the uncompressed edge word with all residuals retained, and to connect the geometric power to every omitted-center cancellation in the globally summed skew operator. Strong convergence, the exponential expansion and its remainder, varying arity, selection of an actual law by Ω, and a measurement or clock interpretation remain separate obligations.

## Verification

Lean 4.35.0 accepted `lean -j1 -DwarningAsError=true -o Relay.olean Relay.lean` with the above two imported modules built. All 26 public theorem probes returned only subsets of `[propext, Quot.sound]`. A separate exact rational calculation applied the two factors directly to 441 signed input pairs (both coordinates from −10 through 10 divided by 3 and 5 respectively) and checked the three depth expressions for n from 0 to 99. The finite comparisons check normalization. They do not address the infinite lift.
