## Statement and scope

CL-114 / GF5, exact source 3f7824836651c66669e79e021a0e5d069b5deb8b. On the actual named adjacent binary Haar modes at every spine address z, the existing K = ffMassTwoRates has rates 1 and 2. Applying the existing ffFeedbackRitz to that K and a unit chart (a,b) gives exactly (-a b²,a² b), zero pairing with the input and squared norm a²b². The unit axes are fixed by the prescribed feedback (its vector is zero there), mixed nonzero coordinates are not, and the full feedback map is nonadditive. The transport result is on the same actual carrier: the canonical one-step shift sends the unit rate-one mode to the unit rate-two mode. It preserves energy pairing but changes the K expectation exactly from 1 to 2.

## Reuse and dependencies

The exact native witnesses are ffMassTwoChart, ff_mass_two_rates_chart, ff_mass_canonical_mode_step, ff_mass_wave_square_on_named_carrier, ff_mass_rate_commutator_exact and ff_mass_wave_extension_not_translation (GenesisMassTransport), and ffFeedbackRitz (GenesisRegionalFeedback). GenesisMassBoostCriterion proves the different conditional reciprocal-product criterion and the proportional-obstruction corollaries; those do not make either Haar rate a mass. The GF5 report and PulledCompetitionDraft have scalar norm/tangency identities, not the named-carrier binding or the following quantitative normalized-filter certificates. The candidate lifts the rational named chart by the same two units, conservatively.

## Derivation and countercheck

For the unit chart the K expectation is E=1+b². Subtracting E(a,b) from (a,2b) gives the displayed native coordinates. Exact norm and tangent pairing follow on the same orthonormal pair. Nonadditivity uses the sum of the two unit axes: each axis gives zero but the second Ritz coordinate of their sum is -1. This is a geometric nonlinear map, not an autonomous physical interaction.

For a prescribed normalized linear filter let r denote relative attenuation of the high-rate mode and let c normalize (a,r b), giving (c a,c r b). Lean proves the exact rate drop c² a² b²(1-r²), its strictness for mixed input and r²<1, and the bound a² times filtered high weight ≤ r²b². The unnormalized relative filter loses norm by b²(1-r²); the normalization is an extra operation. Lean also verifies the algebraic differential after normalization and the high-weight derivative -2a²b².

Classical analytical check, not a Lean theorem about exponentials or ODE existence: put r=exp(-t), c=(a0²+r² b0²)^(-1/2), t≥0. This cancels the common exp(-t) in exp(-tK); ordinary differentiation gives a'=Ea-a, b'=Eb-2b, exactly negative Ritz. If a0≠0 the high weight tends to zero and the sign of a0 is retained; if a0=0 the high axis stays fixed. Both initial nonzero weights remain positive at finite t. Exchanging labels together with their rates merely relabels this result; keeping rates fixed while exchanging coordinates is not a symmetry. A prescribed deterministic preference for the lower rate is neither a symmetric selection rule nor Born sampling; the exact nonzero high-weight drift at mixed inputs also rules out martingale behavior of that weight under this deterministic update.

Bounded localized dipole transport and recovery are distinct from this rate calculation: a transported finite Green dipole can conserve distance-based energy under an isometry, but this neither implies invariance of Haar rates nor supplies a stable particle mode. The native one-versus-two rate witness gives a precise obstruction to declaring the marked Haar rate a conserved excitation identifier for this transport. It is not a no-go for all other excitations or all possible mass invariants.

## Primary sources

Erkki Oja, A Simplified Neuron Model as a Principal Component Analyzer, J. Math. Biol. 15 (1982), 267–273, doi:10.1007/BF00275687. Original PDF inspected at https://neurophysics.ucsd.edu/courses/physics_171/Oja_1982.pdf, p. 268, Eq. (2): a normalized update dividing by Euclidean norm in a different learning model. This supplies context for imposed normalization only, not for the native response, the sign of the present filter or the transport obstruction. The normalized-filter proof here uses direct differentiation.

## Implementation and build evidence

Ritz.lean and Filter.lean are isolated, with exact source imports. Record commands and build results in replay.txt and build.log. The native Lean endpoints are audited in axioms.log. controls.py checks 4,223 exact rational cases independently. The conditional exp(-t) solution is analytical as above; no native physical time or dissipative realization is asserted.

## Result and remaining obligations

Requested native binding, quantitative comparison and transport counterexample are supplied. No new child is claimed: a different physical mass invariant, stable particle ontology or a Born process are not conclusions of this candidate. Independent review is required.

## Integration and paper placement

Consider a native GF5 note after GenesisMassTransport and GenesisRegionalFeedback. Separate the native exact results, the conditional analytical filter, and the transport boundary; do not promote the analogy to a mass measurement or add a new paper release before the independent gates.
