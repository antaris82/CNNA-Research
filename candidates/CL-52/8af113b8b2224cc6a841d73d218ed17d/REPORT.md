# CL-52 / P60: sharp cross-age discrimination obstruction

## Statement and scope

Take the actual native packets (x=e_n+e_{n+1}) and (y=e_{n+1}-e_{n+2}) in a lateral arm. Under an explicitly assumed real pairing-preserving map J, their unit normalizations u and v have overlap 1/2. For every fixed real linear effect F (quadratic form bounded between zero and squared norm), the sum of the two conditional decision errors is at least ((2-\sqrt 3)/2); the larger error and the equal-prior average are each at least ((2-\sqrt 3)/4). Both conditional errors equal the latter bound for a single explicit comparison projection for the specified pair. This is not a statement about one optimum working for every pair of ages simultaneously. Claim 8af113b8b2224cc6a841d73d218ed17d; claim source snapshot 8887017a5ceadf8ccb109d772b3112501909124a. Lean 4.35.0.

## Reuse and dependencies

Phase3_0176.GenesisPhaseStationarity supplies the actual packets, ff_stationarity_cross_age (native pairing one), and ff_stationarity_no_sharp_cut (native qualitative obstruction). The existing ff_buffer_arm_gram supplies the unit orthogonal arm modes; the new native lemma native_packet_self specializes their norm for arbitrary t. Bridge.RealEvaluation transports these exact rational values to the reals. The new comparison proof supplies the quantitative obstruction and equality witness, not a second version of the native no-sharp-cut theorem.

## Derivation and countercheck

For c = sqrt(3), put w± = u+v±c(u−v). Their squared norms are both 6. The difference of their F weights is exactly 4c times the difference of the weights at u and v, by bilinearity. Positivity on w− and the unit effect bound on w+ make the difference at most 6. The orthogonal projection onto w+ attains the bound with both errors equal. The independent Python control reconstructs the raw Gram matrix and sweeps rational 2×2 effects in orthonormal coordinates (u+v)/sqrt(3), u−v. Both effect constraints are tested by principal minors; the diagonal and sqrt(3) coefficients in the decision weights are checked exactly without floating point. Identity and zero effects are in the sweep; the rational matrix for equality has all entries 1/2.

## Primary sources

C. W. Helstrom, “Detection theory and quantum mechanics” (1967), Information and Control 10(3), pp. 254–291, https://doi.org/10.1016/S0019-9958(67)90302-6. Publisher abstract verified: quantum binary decisions are represented via a nonnegative operator bounded by the identity and the optimum uses a projection associated with the positive part of the decision operator. The isolated proof specializes the two-vector pure-state comparison by a direct calculation; it does not depend on importing Helstrom's theorem or imply that his decision operator is realizable by an intrinsic regional cut.

## Implementation and build evidence

CrossAgeEffect.lean; key endpoints native_packet_self, normalized_native_gram, effect_error_sum, effect_error_max, sharp_effect, cross_age_obstruction. The Lean comparison proves idempotence and symmetry of the attaining line projection separately. See build.log and axioms.log. Preliminary attempts hit notation qualification and ambiguous generic/native operations; final replay is clean. The targeted build is not a full production build.

## Result and remaining obligations

Resolved as an isolated, conditional classical comparison candidate, pending independent review and integration. The native Gram lemma uses only propext and Quot.sound; the real comparison also uses Classical.choice. No claim is made that the optimal projection is a native cut or can be constructed by a primitive word. No new blocking child: the theorem quantifies over pairing-preserving comparison maps and neither constructs nor depends on a particular global identification. Supplying measured age as additional data would change the comparison; an age-aware adaptive rule, event selection, and a Born-law derivation are outside this result.

## Integration and paper placement

Place the native norm lemma next to the phase-stationarity results if desired; place the quantitative result in the classical Mathlib bridge and tag it as conditional comparison evidence for Paper E/P60. No production import, catalogue release, or physical detector claim is made by this submission.
