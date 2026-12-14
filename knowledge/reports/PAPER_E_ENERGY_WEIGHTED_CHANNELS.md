# Paper E — From Reversible Response Dynamics to Energy-Weighted Channels: The Boundary of Exclusive Event Formation

Owner-directed manuscript chain, 2026-12-14. Working draft and registration specification, not a released catalogue profile or a peer-reviewed paper. Reuse the broader P56–P63 chain in [MEASUREMENT_REVIEW.md](MEASUREMENT_REVIEW.md). The proof-source snapshot is 2074c50d90ee7526e2fbd5ac6c2032e004865fe2; exact source blob identities and declaration anchors are listed below. Native Lean carrier and existing results are distinguished from elementary analytical consequences, comparisons and open extensions. No new kernel run or host export is claimed by this document.

## Abstract

An explicitly calibrated discrete response system has two persistent register channels whose energies are quadratic in the real source coefficients with a common, geometrically constructed gain. Completeness of the register energy ledger yields normalized squared-amplitude weights on the nonzero-energy domain. Yet a superposed input produces both persistent records, not an exclusive record. Positive quadratic rate functions with the stated calibrations are rigid; even all quadratic preparation moments fail to distinguish an ensemble of exclusively occupied register states from an ensemble with both registers occupied in every member. Equal-energy exclusive targets are separated from a mixed-support state by an attained energy-distance bound. Independent native logical and symmetry results delimit the admissible selection rules. An orthogonal finite-list channel construction extends the energy/readout identities, but not the complete two-register dynamics, to larger arities. These are exact statements about a constructed real response model, not an identification with a physical detector, a derivation of the Born probability law, or a general impossibility theorem for measurement.

## 1. Carrier and construction dependencies

Fix an ambient rootless Omega node p, the native named Haar energy completion H(p), the scalar carrier F = TreeR QStar, the symmetric pairing B and E(x)=B(x,x). Write P for the actual reminimization projections, A for addition, S for scalar action. These notations abbreviate native operators, not newly postulated Hilbert-space objects. Paper A/F0 must supply the construction and pairing laws, energy definiteness, projection self-adjointness/idempotence, linearity and scaling. Do not equate this energy form with a physical Hamiltonian or field energy.

For the calibrated DRP construction fix a lateral site g with g.arity = TreeN.zero (the binary-site hypothesis of the actual theorems), a partner index f with TreeN.PathLE g.arity f, and arbitrary n : TreeN. Let c = ffRecordSelfAmplitude g f, X(a,b)=ffDRPSourceOnly p g f a b, W_m=ffDRPProtectedRounds p g f · m, and P_i=omegaHaarCompletion_reminimize p (ffDRPRegisterCut g i), i=false,true. The observation horizon is m=4+n in native TreeN notation, not a physical time unit. These parameters are explicit hypotheses/choices, not dynamically derived unique detector parameters. Positive gain is separately witnessed at f=TreeN.one for a binary site; do not infer strict positivity at all parameter values from nonnegativity.

## 2. Source preparation, dynamics and derived common gain

The source is explicitly constructed with the calibrated mouth and tail, using the native recurrence. For orientation, the mouth is c^2(a+b); the calibrated emissions are c^3(a+b), c^3(a-b), -c(a+b), -c(a-b), with the terminal recurrence returning to zero. The actual source-span theorem gives

$$X(a,b)=aX(1,0)+bX(0,1).$$

The native protected-rounds energy theorem states E(W_m x)=E(x) at the binary site. At the observation horizon the source-calibrated vector theorem expresses the register state as two stored packets with amplitudes (-c)a, -((-c)b) and c^3 a, -(c^3 b) at the specified distinct ages. The register-energy theorem evaluates the actual projection of that state. It gives

$$G=2c^2+2c^6,\quad E_L(a,b;n)=E(P_L W_{4+n}X(a,b))=Ga^2,\quad E_R(a,b;n)=Gb^2.$$

The factor two and both powers arise from the packet construction, not a postulated probability. The source-effect-complete theorem gives

$$E_L+E_R=E(X(a,b))=G(a^2+b^2).$$

Use the native source-calibration proofs for this formula; do not substitute a generic orthonormal-basis argument for the actual calibrated packet calculation. Equality holds for every n, hence persistence of the energy ledger after the specified horizon. Persistence here means invariant energy at the specified register cut along this family of rounds, not thermodynamic equilibrium, a fixed spatial point, or an irreversible physical event.

The pullback theorem supplies the actual native adjoint W_m^* through reverse rounds and the effect E(P_i W_m x)=B(x,W_m^*P_i W_m x). On the calibrated sources the pulled-back register projection recovers X(a,0) or X(0,b), with the same energies. This is a source-specific effect identity, not a claim that arbitrary inputs are fully accounted for by these two registers. The common quadratic geometry can also be read on the source plane.

## 3. Normalized weights — analytical consequence to be bound

On the strictly positive total-energy domain E(X)>0 (constructively sufficient for division; mere inequality E(X)≠0 is not a substitute for apartness), the nonnegative factor G is strictly positive and a^2+b^2>0. Equivalently one may explicitly require both strict inequalities when stating the normalized result. Divide the complete ledger by E(X):

$$w_L=E_L/E(X)=a^2/(a^2+b^2),\quad w_R=b^2/(a^2+b^2),\quad w_L+w_R=1.$$

Both weights belong to [0,1]. For unit coefficient norm they reduce to a^2 and b^2. The zero-energy case has no defined normalized weights. This is an elementary analytical deduction from the actual source theorems, not a newly identified native normalization endpoint. Before completed-result release, find an exact native endpoint for the ratios and their domain or register a precise proof obligation using the existing scalar inverse/apartness API. Do not insert normalized probabilities as premises. These are dimensionless energy fractions; their equality with event frequencies or rates is not established.

## 4. Rigidity is conditional, not a stochastic law

Suppose L(a,b)=k_L a^2+l_L ab+m_L b^2 and R has the same quadratic form with its own coefficients. Require positivity for every a,b and calibrations L(1,0)=gamma, L(0,1)=0, R(1,0)=0, R(0,1)=gamma. The native rate-rigidity theorem proves L=gamma a^2, R=gamma b^2. In particular positivity and an exactly dark axis force the mixed coefficient to vanish; a candidate with nonzero mixed term would admit a negative value. The native cross-multiplied identity G L=gamma E_L and G R=gamma E_R, and its weighted-list counterpart, compare these rate candidates with actual records without division. Neither the quadratic-rate premise nor a clock-to-count law follows from the construction. No positivity or calibration is silently inferred from observed events.

## 5. Persistence does not imply exclusivity

Define record occupancy by the actual nonzero register projection/energy in the specified calibrated model; distinguish nonzero from strict positivity over the constructive scalar carrier. ExactlyOne(p,q)=(p and not q) or (q and not p). For G≠0, a≠0, b≠0, the actual record theorem proves both energies nonzero, neither equal to the total, for every n. A concrete nonvacuous witness at the positive binary/ternary gain uses X(1,0) and X(3/5,4/5). Both have source energy G. The first has (E_L,E_R)=(G,0), the second (9G/25,16G/25). Thus complete, persistent energy transfer into the two registers is not a proof of exactly one occupied register. For rational witnesses positivity is certified; no use of LPO is needed.

The general native additive obstruction: let T preserve addition and let the two linear register projections give mutually exclusive nonzero responses on separate u and v. Then on u+v both original nonzero responses survive; ExactlyOne fails. This statement concerns the actual unconditioned linear response and its calibrated projections. It does not exclude nonlinear or conditioned descriptions, context-dependent selection or enlarged hidden variables. Nor does it require that a physical click consume the entire energy of its source.

## 6. Quadratic ensemble indistinguishability

Let a=3/5, b=4/5. Compare the finite, equally weighted preparation lists

$$A=[(1,0),(1,0),(0,1),(0,1)],\qquad C=[(a,b),(a,-b),(b,a),(b,-a)].$$

For every real quadratic q(s,t)=ks^2+lst+mt^2, the sum on either list is 2(k+m) because a^2+b^2=1 and opposite signs cancel cross terms. Thus both have mean native energy G/2 in each register; the actual source probe-product theorem gives equality for all pairs of native linear pairing probes. Yet every member of A occupies exactly one register, whereas every member of C occupies both. On these lists the joint register-energy product has mean 0 for A and 144 G^2/625 for C (analytical arithmetic consequence). This latter discriminator is fourth order in source coefficients, not included in the equality of quadratic moments.

Conclusion: the stated quadratic ensemble data do not determine individual register occupancy in this model. The lists are deterministic preparations, not samples generated by an emergent stochastic process. No claim is made that distinct ensembles with the same ordinary quantum density operator can be distinguished by ordinary measurements on that density operator; member labels or additional information may be needed. The usual density-matrix ensemble nonuniqueness is known, see section 10. Our source-specific record construction and exact scope must be the focus, not a novelty claim for the ensemble algebra.

## 7. Geometry of exclusive targets

Take a,b>0 with a^2+b^2=1, and x=W_{4+n}X(a,b). For any same-energy y fixed by P_L, the native exclusive-shell theorem gives the attained minimum of E(x-y)=2G(1-a); for P_R it gives 2G(1-b). The equality case is the actual corresponding unit-axis source evolved by the same rounds. Thus if G>0 and both coefficients are positive, the nearest of these same-energy exclusive-register targets has squared-energy distance 2G(1-max(a,b))>0 (the min/max comparison is analytical notation, not a new native endpoint). At (3/5,4/5) the two minima are 4G/5 and 2G/5. This quantifies the size of the change required to reach either fixed-register same-energy target; it is not a dynamical cost, a metric in physical spacetime, or a general lower bound for arbitrary effective detector records. Zero energy, arbitrary signs, and changed energy are outside the stated shell theorem.

## 8. Information and constructive logical selection boundaries

The same-energy witness above is not a witness of equal full regional state. Separate native regional-read and later-prediction counterexamples establish limits under their own read maps and hypotheses (P57/P112 and GenesisDRPRegionalReadBoundary); use their exact quantifiers, not a global impossibility assertion.

At the positive binary/ternary gain the actual single-record energy e(t)=Gt^2 satisfies e(t)=0 iff t=0 and e(t)>0 iff t is apart from zero. Universal zero/nonzero decision is equivalent to WLPO; universal conversion from nonzero to positive is equivalent to Markov's principle; zero/positive decision is equivalent to LPO. No fixed finite-prefix correct dark/positive classifier exists on the named delayed-hit scalar family. These are constructive logical calibrations on specified domains, not empirical physical undecidability.

For two positive records a common predicate evaluated only on equal weights cannot yield exactly one; a deterministic channel-swap-equivariant selector cannot choose one from a swap-fixed input. In the actual Boolean occupancy encoding, independent context-free positive-preserving maps fail, and a sound monotone resolution also fails: retaining the two single-positive inputs and monotonicity force both outputs true on (true,true). A priority rule can select one, but breaks exchange symmetry; this is a counterexample to an unconditional impossibility claim and is not a derived selection law. Positive-energy monotonicity has its own native theorem. The native quadratic deterministic-recoding obstruction has additional axis and parallelogram hypotheses; it excludes that contract only.

Nonunitary compression/decoherence alone does not imply individual exclusivity: a nonselective diagonal mixture retains both weights. This standard analytical comparison is not a new native CP theorem. See P58–P60 and their existing CL-50–52 for the actual compatible realization; P62/CL-53 for leakage/logical calibration. Keep the mathematical selection question distinct from empirical detector dynamics.

## 9. Orthogonal finite-list channel branch

For fixed native site/arity and duplicate-free L of Child(r248Arity k), let u_i=ffMCArm p v k i and x=ffMCArmList p v k L f with coefficients f(i). The actual distinct arms are normalized and mutually orthogonal; the finite-list theorem gives

$$x=\sum_{i\in L} f(i)u_i,\qquad E(x)=\sum_{i\in L} f(i)^2,\qquad P_j x=f(j)u_j\ (j\in L).$$

Hence individual projected energies are f(j)^2 and their finite sum equals E(x). On a strictly positive sum, the analytical fractions are w_j=f(j)^2/sum_i f(i)^2. No duplicates; empty lists and zero vectors have no normalized weights. Arbitrary finite list length is bounded by the chosen arity, with varying arities needed for unbounded finite cardinality. A three-arm chart is a special case. This is an independently constructed arm/readout family, not the calibrated two-channel register model with G generalized to all arities. Orthogonality/energy readout does not prove a joint persistent n-register transfer mechanism. A conditional sum-and-energy invariant can obstruct single support, but the unweighted sum is not assumed to be invariant under all native dynamics. No general single-channel no-go is claimed.

## 10. Related work and precise research boundary

Neumaier and Stoer, *Measurement in a Laplacian Quantum Universe*, Entropy 28 (2026) 1265, https://doi.org/10.3390/e28111265, publisher HTML sections 4.3–4.4 and conclusions inspected 2026-12-14. MI1 concerns a localized detector with a classical-field-integral rise and persistent local equilibrium; MI2 concerns emergence of the appropriate reduced stochastic rate. Both and collapse MC are explicitly open there. Our constructed register energy and persistence do not establish either MI1 or MI2. Do not substitute the native energy form for the required physical intensity. A reduction in explanatory primitives is not proof of physical realization.

Hughston, Jozsa and Wootters, *A complete classification of quantum ensembles having a given density matrix*, Phys. Lett. A 183 (1993), 14–18, https://doi.org/10.1016/0375-9601(93)90880-9. Publisher abstract checked 2026-12-14; full text not inspected. The known ensemble-decomposition nonuniqueness is a direct comparison for section 6. No priority/novelty claim. Independent reviewers must assess the specific native construction and its relation to prior measurement/record and contextuality results; the present literature check is not exhaustive.

The actual unresolved physical questions are which effective dynamical structure yields an exclusive persistent response and how an event-rate or frequency law follows. They are open extensions, not hypotheses smuggled into the completed results. The stronger finite-list persistent-register dynamics is also excluded from the proven list-energy claim.

## 11. Catalogue registration and independent review handoff

The following is a manuscript selection map, not a second canonical catalogue. Reuse current P10, P46, P56–P63, P112 and other exact existing profiles where their actual revision and anchor closure cover the result. Before assigning new IDs, replay the canonical catalogue and search exact FQNs and linked obligations. No release is inherited from source presence or these notes. Use the existing author-delta/review workflow, not an editable parallel registry.

| Chain unit | Exact review scope / registration action |
|---|---|
| E-W1 | Source preparation, protected evolution, calibrated gain, completeness and persistence (sections 1–2). Search P10/P61/P63, bind every actual endpoint; add narrow profile only if missing. |
| E-W2 | Actual source pullback and effect energies (section 2). Separate from general CP instrument in P59; bind the native endpoints. |
| E-W3 | Positive-domain normalization on the actual source, including zero-energy exclusion (section 3). Search for an exact theorem, otherwise register required proof for this proposed completed-result claim. |
| E-W4 | Conditional positive quadratic rigidity and native cross-multiplied rate comparison (section 4). No rate emergence. |
| E-W5 | Native persistent dual records, explicit equal-energy witness and additive obstruction (section 5). Reuse P63 where exact. |
| E-W6 | Actual equal quadratic preparation moments with different occupancy (section 6). Include only the native identities in the completed scope; fourth-order numerical illustration separately identified unless exact endpoint exists. |
| E-W7 | Native sharp same-energy exclusive-shell distance (section 7). No stronger dynamical claim. |
| E-W8 | Exact constructive/symmetry/monotonicity boundaries (section 8). Reuse P46/P63, link CL-53 only for its actual combined leakage claim; do not turn an excluded stronger statement into a required proof. |
| E-W9 | Duplicate-free finite-list arm energies and projections (section 9). Normalized ratios require exact endpoint search and, if missing, a required-proof task; no persistent-register claim. |

These local section labels are not P or CL IDs. Registration remains pending until a fresh replay yields exact canonical rows, current revisions, complete native anchor identities and any genuinely missing required proof links. The present connector session does not have a validated local catalogue replay or Lean runtime; do not manufacture IDs, scope digests, host evidence, or reviewer events. ChatGPT must perform canonical registration and initial submission; Claude independently reviews; ChatGPT counterchecks the exact revision. Retain the completed-result gate and external-peer-review status. Check already-open work before assigning any new obligation; do not duplicate reserved tasks. For the proposed normalized-weight endpoints use a source-specific statement with strict denominator positivity, actual register energies, native inverses and finite sum (including all domain premises), not an arbitrary abstract probability vector. For optional stronger finite-list persistent dynamics, first define an actual construction and search existing work; this is not required to release the narrower arm theorem.

## 12. Exact source anchors and reproducibility

All listed FQNs have prefix LocalStar.Rootless. Links point to the fixed source snapshot. Source blob SHA-1 is a Git identity, not a kernel closure digest or SHA-256 host evidence. Existing source-bound host exports must be checked during catalogue registration. No new source or Lean configuration has been changed. The previous report's full dependency chain, exact scalar API and native proof premises remain authoritative over this notation.

- [GenesisDRPTwoChannel](https://github.com/antaris82/CNNA-Research/blob/2074c50d90ee7526e2fbd5ac6c2032e004865fe2/PHASE_III/Phase3_0183/GenesisDRPTwoChannel.lean) (blob `da92429f57fd50964f15fa7386471cceb1d85577`): `ff_drp_bank_energy`.
- [GenesisDRPProtectedBridge](https://github.com/antaris82/CNNA-Research/blob/2074c50d90ee7526e2fbd5ac6c2032e004865fe2/PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean) (blob `ac8df2701d20e24527405f4954e35379fe08e990`): `ff_drp_protected_rounds_energy`.
- [GenesisDRPSourceCalibration](https://github.com/antaris82/CNNA-Research/blob/2074c50d90ee7526e2fbd5ac6c2032e004865fe2/PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean) (blob `fac0586db01f7634335a781b106df8e87ff7087a`): `ffDRPSourceOnly`, `ff_drp_source_span`, `ff_drp_calibrated_recurrence`, `ff_drp_source_calibrated_vectors`, `ff_drp_source_calibrated_register_energy`, `ff_drp_source_effect_complete`.
- [GenesisDRPRegionalReadBoundary](https://github.com/antaris82/CNNA-Research/blob/2074c50d90ee7526e2fbd5ac6c2032e004865fe2/PHASE_III/Phase3_0188/GenesisDRPRegionalReadBoundary.lean) (blob `1a33902bc17096c40f8ad8d65f366070970b8de8`): `ff_drp_sibling_noncross_blind`, `ff_drp_box_even_prediction_budget`.
- [GenesisDRPExclusiveRecord](https://github.com/antaris82/CNNA-Research/blob/2074c50d90ee7526e2fbd5ac6c2032e004865fe2/PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean) (blob `d27dd1cbbe354d03f4e11da79547fb83be9e3584`): `FFDRPExactlyOne`, `ffDRPRecordGain`, `ffDRPRecordE`, `ff_drp_calibrated_source_energy`, `ff_drp_linear_records_both`, `ff_drp_calibrated_both_permanent`, `ff_drp_calibrated_balanced_common_rule`, `ff_drp_calibrated_no_equivariant_selection`, `ff_drp_same_source_energy_two_records`, `ff_drp_binary_ternary_gain_nonzero`, `ff_drp_no_quadratic_deterministic_recoding`.
- [GenesisDRPRateIdentifiability](https://github.com/antaris82/CNNA-Research/blob/2074c50d90ee7526e2fbd5ac6c2032e004865fe2/PHASE_III/Phase3_0189/GenesisDRPRateIdentifiability.lean) (blob `1ddabed421fda513d7f0d2101ac0a4a6377412d7`): `ff_drp_ensemble_same_quadratics`, `ff_drp_native_equal_mean_weight`, `ff_drp_axis_ensemble_one`, `ff_drp_coherent_ensemble_two`, `ff_drp_actual_source_same_probe_moments`.
- [GenesisDRPRateRigidity](https://github.com/antaris82/CNNA-Research/blob/2074c50d90ee7526e2fbd5ac6c2032e004865fe2/PHASE_III/Phase3_0189/GenesisDRPRateRigidity.lean) (blob `6157fcfed9da5db6233dac27e6cd23eb26712d9f`): `ff_drp_two_calibrated_rates_unique`, `ff_drp_rate_equals_native_record_weight`, `ff_drp_weighted_rate_equals_native_record_weight`.
- [GenesisDRPRecordPullback](https://github.com/antaris82/CNNA-Research/blob/2074c50d90ee7526e2fbd5ac6c2032e004865fe2/PHASE_III/Phase3_0193/GenesisDRPRecordPullback.lean) (blob `ea4a9778a2b65687818b75d32f0403f8fc9cdecd`): `ff_drp_protected_rounds_native_adjoint`, `ff_drp_pulled_record_observed_energy`, `ff_drp_register_projection_calibrated_source`, `ff_drp_pullback_recovers_source_axes`, `ff_drp_pulled_axes_energy`.
- [GenesisDRPExclusiveDistance](https://github.com/antaris82/CNNA-Research/blob/2074c50d90ee7526e2fbd5ac6c2032e004865fe2/PHASE_III/Phase3_0196/GenesisDRPExclusiveDistance.lean) (blob `c7d99afbf6922d089a80a669f2b9ad7f862a8760`): `ff_drp_exclusive_distance_defect`, `ff_drp_exclusive_distance_lower`, `ff_drp_exclusive_distance_attained`, `ff_drp_actual_exclusive_shell_lr`.
- [GenesisDRPRecordLogic](https://github.com/antaris82/CNNA-Research/blob/2074c50d90ee7526e2fbd5ac6c2032e004865fe2/PHASE_III/Phase3_0198/GenesisDRPRecordLogic.lean) (blob `63b88515e9d4fac37de75dd2ac90f3cb149ca0e2`): `ff_logic_record_formula`, `ff_logic_record_positive_iff`, `ff_logic_record_zero_iff`, `ff_logic_record_wlpo`, `ff_logic_record_markov`, `ff_logic_record_lpo`, `ff_logic_record_no_finite_dark_certificate`.
- [GenesisDRPXorBoundary](https://github.com/antaris82/CNNA-Research/blob/2074c50d90ee7526e2fbd5ac6c2032e004865fe2/PHASE_III/Phase3_0198/GenesisDRPXorBoundary.lean) (blob `8e47a4f0ec773517452b5722ade8bb926655ed74`): `ff_xor_native_truth_table`, `ff_xor_native_context_free_obstruction`, `ff_xor_native_swap_obstruction`, `ff_xor_native_no_monotone_resolution`, `ff_xor_native_energy_monotone_obstruction`.
- [FoilMultiChannelChart](https://github.com/antaris82/CNNA-Research/blob/2074c50d90ee7526e2fbd5ac6c2032e004865fe2/PHASE_III/Phase3_0202/FoilMultiChannelChart.lean) (blob `70909da0e81746837780c368962911715db9dc80`): `ff_mc_arm_gram`, `ff_mc_chart_pair`, `ff_mc_arm_chart_reads`.
- [FoilMultiChannelList](https://github.com/antaris82/CNNA-Research/blob/2074c50d90ee7526e2fbd5ac6c2032e004865fe2/PHASE_III/Phase3_0202/FoilMultiChannelList.lean) (blob `0d0590257631d7a0d5d646f4b9ed82dd4f59dd70`): `ff_mc_arm_list_energy`, `ff_mc_arm_list_read`, `ff_mc_sum_energy_excludes_single`.

## 13. Owner-directed research extensions — autonomous formation of an exclusive event (2026-12-14)

The next research objective is not to impose a Born-weighted selector on the already constructed energy channels, but to determine whether the actual response dynamics can generate a persistent exclusive event autonomously. Both a constructive realization and a sharply scoped no-go result are acceptable research outcomes. The nine extensions below belong to E-W1–E-W9; they are not new completed theorems, canonical P/CL identifiers, or permissions to bypass the existing claim/review protocol. A continuous or infinite carrier is a hypothesis to test, not a necessary consequence of the present results.

### Common specification and acceptance conditions

Start on the native carrier and reuse the generated response operations, actual regional cuts, protected packets and named completion. Specify a global state z (including source, detector, shared/exterior degrees of freedom), an admissible preparation class, a fixed autonomous update F on that class and actual local observables r_i. For a discrete trajectory z_n=F^n z_0, define candidate event evidence from the local response and its persistence; for a continuous realization bind the flow and observations to the native operations first. State whether event evidence is a proposition, a decidable finite certificate, or a limiting statement. If an event is a persistent detector mark, distinguish its energy from the entire source-channel energy. A click need not exhaust the source energy.

For any admissible preparation in the claimed single-event class, the desired endpoint must separately establish:

- At most one: no two distinct channels acquire persistent event records from the same preparation.
- At least one: a finite witness or a precisely stated limiting event exists; do not infer existence from exclusion. Include dark inputs, no-capture cases, nontermination, simultaneous threshold crossings and ties as explicit scope or counterexamples.
- Persistence: the recorded label is unchanged by later allowed evolution over the claimed horizon, with its actual local energy/readout condition.
- Conservation and autonomy: derive the global energy ledger and any compensating exterior overlap; no externally selected operator schedule, hidden winner label, prescribed per-event reset, or unproved autonomous quotient.
- Calibration and robustness: recover the two axis cases, analyze nonzero superpositions, balanced and signed inputs, perturbations and channel permutations. Separate actual microscopic asymmetry from a priority rule. State if conclusions are universal, generic under a proved notion of genericity, or conditional on a named preparation.

A proof for an arbitrary chosen nonlinear map, threshold selector or stochastic kernel is a comparison/foil unless its structure and parameters are independently derived from native data. Do not equate autonomous dynamics with nonlinearity. Fixed global linear evolution can generate nontrivial local trajectories, but a fixed final linear read with axis calibration still obeys the additive obstruction even on an infinite-dimensional carrier.

### E-W1 — Shared resource and actual interaction geometry

**Open investigation.** Construct or exclude a genuinely shared, finite-capacity resource within the actual response geometry, fed by both calibrated channels. Determine the accessible and exterior subspaces and derive a capacity/energy balance from the existing pairing/projection laws. Test whether a first local change depletes or redistributes the same accessible resource for the other channel. Do not begin with a resource consisting of an exclusive token or with a preselected winner. Reuse ff_drp_reservoir_confined_orthogonal_balance, ff_drp_reservoir_confined_no_depletion, ff_drp_complete_depletion_leakage, ff_foil_race_cells_total_energy, ff_foil_cell_reflect_cross and ff_foil_fresh_prefix_budget. Examine frozen versus fresh exterior modes and compensating overlap; a shared energy bound is not yet a shared interaction.

Target: explicit source-to-resource-to-register maps and a conserved ledger for the *same* evolution on single-axis and superposed inputs, or a counterexample/no-go for a specified class. Test confinement, orthogonality, fixed ready states, zero resource and replenishment. Depends on E-W1's existing calibrated gain and E-W2's actual reads.

### E-W2 — Global versus regional autonomy and hidden information

**Open investigation.** Identify the minimal actual state/read extension that supports autonomous evolution of the coupled interaction. For a proposed read R, prove or refute fibre stability R(x)=R(y) implies R(Fx)=R(Fy) on the admissible class. If it holds, derive the induced step on the image; if not, exhibit explicit same-read/different-future witnesses and identify their missing degrees of freedom. Reuse ff_foil_autonomy_fibre, ff_foil_autonomy_section_iff, ff_foil_autonomy_read_no_factor, ff_drp_sibling_noncross_blind and P57/P112. Compare finite retained reservoir coordinates with tracked exterior tails and compatible continuum realization. No assumption of tensor separability, arbitrary closure or physical Markovianity. Existing CL-50/51 concern narrower actual CP/instrument bridges; link only their exact scope, not the new interaction as already solved.

Target: a native autonomous state/quotient construction with exact read identities, or a fibre counterexample with a precisely stated obstruction and next candidate enlargement.

### E-W3 — Resource budget, normalization and exclusive capacity

**Required proof for the proposed completed normalization claim.** Retain section 3: strict denominator positivity, native inverse/cancellation, completeness, zero-energy exclusion and finite-list counterpart E-W9. Search exact endpoints before opening a canonical task.

**Open investigation.** Derive from the shared interaction a budget and actual event certificate sufficient to imply at most one event. For example, if persistent independent marks require more than half of a conserved accessible capacity each, prove the capacity inequality on all allowed states before inferring exclusion. The threshold/cost is a testable premise until independently derived; do not choose it to obtain XOR. The existing ff_foil_race_no_double_before_total and ff_foil_race_not_both_below_at_total are conditional scalar inequalities, not a proof of first crossing, no ties, or liveness. Reuse ff_foil_fresh_total_bound and actual cell energy identities. Account for residual energy, replenishment and repeated trials.

Target: an actual invariant or sharp obstruction to a resource-only exclusion proof; report separately whether zero, one or multiple events remain possible. Keep normalized source energy fractions distinct from event energy costs and rates.

### E-W4 — Autonomous suppression and response feedback

**Open investigation.** Test whether the event-generating local interaction changes the available coupling to other channels autonomously, without a postulated nonlinear selector. Start with the generated cell reflections, native ready/armed release and protected feeder maps; check the relevant response algebra and the affine-response obstruction ff_affine_response_product_gain_zero / ff_affine_native_bank_head_no_go. Derive a common update for source and detector, with any state-dependent effective behavior explained by the actual global or reduced dynamics. Check that the update for one axis is not a different externally selected word than for the other axis.

Target: a persistent event set for each channel and an invariant that precludes later competing records from the same preparation, or a no-go showing that the actual update remains in the calibrated linear class. Distinguish suppression of further event certificates from suppression of all competing amplitudes. Reuse CL-50 and CL-53 only for their exact reduction/leakage statements. Do not assume nonlinear feedback is necessary or sufficient in advance.

### E-W5 — Existence, exclusivity and persistent first event

**Open investigation; central decision gate.** Compose E-W1–W4 on one actual interaction, not merely on separate models with matching symbols. Use the existing phase-ready/armed and protected-feed results to derive or refute a first event and a stable mark. Formulate explicit predicate Event_i(z_0,n) for evidence at the named step, distinguish first hit from an ongoing old mark, and prove at most one across the entire trial history (not only at one time). Independently prove existence on the admissible non-dark preparation class, including the balanced case. If existence is only asymptotic, distinguish approach to a register from a finite registered event; if a clock or stopping rule is used, derive it rather than selecting a winning channel externally. A simultaneous first hit is a separate case, not an automatic priority choice.

Target: a theorem with existence, uniqueness, persistence, calibration and energy ledger, or a counterexample for each failed condition. Reuse ff_drp_phase_release_round_armed, ff_drp_phase_release_round_old, ff_foil_feeder_protected and ff_drp_calibrated_both_permanent. The old linear nonexclusivity theorem must remain valid; a positive result must explicitly identify which of its hypotheses or output predicates changes.

### E-W6 — Emergent statistical law and identifiability

**Open investigation, downstream of E-W5.** First derive the deterministic count identities for the actual event certificates over repeated preparations or a sustained source, including reset/renewal, simultaneous events and no-event counts. Let N_i(N) count distinct events of label i over N eligible trials and M(N) count eligible events; prove the appropriate denominator convention and ledger before discussing limiting relative frequencies. For a source with no capture loss, the proposed target N_i(N)/N -> E_i/E_total is meaningful only on a specified preparation/trajectory class and with a proved convergence notion. Otherwise distinguish conditional frequencies given capture from unconditional rates per time. For stationary rates, separately define elapsed time and intensity. A stochastic statement requires an independently justified ensemble/measure or ergodic law on actual hidden states; specifying a uniform seed, a Born-distributed initial condition, a proportional hazard or an independent reset is an additional model hypothesis, not a derivation.

Reuse GenesisDRPCountBridge, GenesisDRPSerialCounter, GenesisDRPBatchCount, ff_drp_parallel_count_balance, ff_drp_residue_pair_same_marginal_lists, ff_drp_residue_pair_joint_control, ff_arc_native_harmonic_prefix and ff_arc_common_frequency_dot_fixed. Compare CL-57 only for the existing rotation/equidistribution scope; common frequencies do not imply mixing or independence. Test deterministic resonances, correlated seeds, unequal flux, varying observation windows and quadratic-moment-equivalent ensembles. Seek a proved discrepancy bound, limiting mean rates, and joint counting law as separate endpoints, or show these are underdetermined even given the full proposed event dynamics. Do not conflate mean energy equality with a frequency theorem. No collapse/MC claim.

### E-W7 — Continuous dynamics, discontinuous outcomes and limiting selection

**Open investigation.** Transfer the actual native source/response/observable family to a named compatible continuum carrier with explicit continuity, domain, approximation and tail-modulus assumptions. Compare the finite discrete, completion and infinite-time limits; prove which limits commute with regional projection and record evidence. The following elementary comparison obstruction is a proof target for a bound realization: on a connected preparation space, an everywhere-defined continuous map into the finite discrete label set is constant. Equivalently a continuous map into two disjoint open-and-closed event classes cannot realize both labels on a connected image. Exact positive exclusive records with a continuous two-energy read provide such relatively open classes if their union covers the image. Verify connectedness and continuity in the actual topology before invoking this argument; arbitrary constructive scalar topology is not silently identified with classical connectedness.

Test whether a nonuniform/asymptotic limit, state-dependent first-hit time, threshold boundary or restricted/disconnected admissible state class can evade the comparison obstruction. Continuous evolution can admit discontinuous event labels; the statement is not a no-go for continuous dynamics itself. Examine the native E-W7 sharp energy-distance bound and finite-prefix evidence restrictions. Do not assume the exclusive targets are attracting basins: an isometry preserves distances; prove convergence or loss of local distinguishability in the correct topology instead. Derive boundaries, stability and tie behavior, or a conditional no-go on the actual carrier.

Target: a precise continuum-bound theorem, a counterexample, or an explicit missing native-to-classical bridge. Test a finite-dimensional autonomous countermodel first; necessity of infinitely many degrees of freedom would require excluding the specified finite class, not merely finding a continuous model.

### E-W8 — No-go classification, logical strength and possible escape

**Open investigation.** Organize a hypothesis lattice for additive/affine evolution, fixed final projections, swap covariance, context-free predicates, monotone resolution, finite certificate access, connectedness and continuity. For each existing no-go, record the exact input class, observable, quantifier and conclusion, then test the minimal change permitted by the actual response algebra. Reuse GenesisDRPExclusiveRecord, GenesisDRPXorBoundary, GenesisDRPRecordLogic, GenesisFoilSelectionNoGo, GenesisFoilAutonomy and GenesisDRPAffineResponse. Separate constructive WLPO/MP/LPO (and CL-43's exact LLPO scope if needed) from physical determinism and from algorithmic termination. Do not use a nonconstructive existence proof as a finite observable event. Investigate robust positive-margin events versus exact darkness, including boundary preparations.

Target: a source-bound no-go/escape matrix with proved counterexamples and exact positive realizations where possible; no universal DRP no-go unless its actual quantified class is proved. A priority selector, externally sampled label, state-dependent operator chosen by the target or postselection may serve as a foil but not a derived solution. E-W5 and W7 can feed new hypotheses back into this matrix.

### E-W9 — Many-channel autonomous competition

**Open investigation.** Extend the actual duplicate-free normalized arm/list construction to three channels first, then arbitrary inhabited finite lists under their arity bounds. Use ff_mc_arm_list_energy/read, ff_mc_native_sweep_invariant, ff_mc_native_target_exclusion, ff_foil_cell_reflect_spectator and ff_foil_feeder_protected as separate building blocks, not as evidence of a shared persistent n-register system. Preserve the actual orthogonal readouts, test a common resource and the total ledger, prove at-most-one, liveness and persistence independently. Test equal-weight symmetric inputs, ties, zero/empty/singleton lists, spectator leakage, collective-mode cancellation, all permutations and sweep resonances. The unweighted coefficient sum is not assumed to be invariant under native sweeps; use the actual invariant axis. A two-channel proof is not an n-channel induction without a composition/compatibility theorem.

Target: a concrete three-channel positive realization or scoped counterexample, then an exact finite-list generalization if justified, plus normalized-energy ratios on their positive denominator domain. Only after E-W6 can a many-channel frequency law be considered. Do not identify arms with the complete calibrated persistent two-register writer.

### Dependency order and stop criteria

First complete source/anchor inventory and E-W3's normalization binding; then E-W1/E-W2 (shared geometry and state autonomy), E-W3/E-W4 (budget and feedback), E-W5 (actual exclusivity). In parallel E-W7/E-W8 examine continuum and structural obstructions; E-W9 tests three-arm compatibility early, before claiming generalization. E-W6's statistical target is downstream of actual event definition and liveness. A conditional negative theorem or reproducible counterexample is productive; stop the excluded branch rather than changing the specification without notice. Do not prioritize an imposed frequency fit over the event-existence proof.

The E-W labels are manuscript navigation only. Register new mathematical claims and required proofs with exact source-bound canonical rows after fresh replay; link existing CL-13/13a (real drain), CL-43 (LLPO), CL-50–53 (reduction/instrument/discrimination/leakage), CL-57 (rotation frequency comparison) only when their actual current task targets match. Existing narrower released results must not be blocked by these stronger research extensions; any newly asserted unproved result requires its own revision-bound proof obligation. No reserved task is reassigned. Claude reviews the exact claims; ChatGPT counterchecks; Dot/Claude may attack newly registered unreserved obligations according to the current role protocol. These research specifications are not automatic scheduler reservations.

### Reuse audit for section 13

The following additional source files were located at the inspected snapshot e0c71ddf34dc07980752b50bad3c434ee2c811b0; the displayed declaration names and selected race-budget, feeder and autonomy signatures were inspected. The exact source and kernel dependencies must still be bound during canonical registration. No new Lean execution, independent review, exhaustive catalogue replay or literature validation is claimed for these proposed research targets.

| Source module | Git blob SHA-1 |
|---|---|
| GenesisDRPReservoirObstruction (0185) | 4153d77f9dec93284f3f7c1b07ac73434376a9e0 |
| GenesisDRPReadyCapacity (0185) | 2781d3fcc3a720d20ba17dff4ea9c13b36e7a994 |
| GenesisDRPPhaseRelease (0185) | 8c90670edf19a29c50775ab9f5069383ef1226d7 |
| GenesisFoilResidualRace (0190) | 3a1591e1cf3eebd6e6f5e95b6c740347722f048c |
| GenesisFoilCellMixing (0191) | a8d5f1d596cd6ae3a1a5549126bc08da24e4a5ff |
| GenesisFoilRaceBudget (0191) | ff2819c4dcd00701151d67e447effd16191364df |
| GenesisFoilExteriorBudget (0192) | b85b8200daf653fba161d7ecad1c2808e8b03c1f |
| GenesisDRPAffineResponse (0197) | 7266ae48436a2bbe5c6944dec095f24a68dc9365 |
| GenesisFoilAutonomy (0198) | 09459372bf184a719ffbc2eadad84abf4e7ac0f0 |
| GenesisDRPPhaseMeasure (0198) | 8ac36096fb89ccbeec3288ec792c481b06b1ee36 |
| FoilProtectedFeeder (0201) | 9807e31a3ceca75483c4d481971e0b102c58db0f |
| FoilMultiChannelCycle (0202) | 1708ecf3368cb481635aa1755d97e3393196a0e2 |
| GenesisDRPResidualCoupling (0206) | e7f69371a24913db6bc83a0889e7cec8afce71f1 |

## 14. Owner-directed cross-chain continuation — temporal weights and nested detector elements (2026-12-14)

These are the two omitted lines of investigation from the earlier DRP/Galton and continuum-selection discussions. They are part of E-W1–E-W9, not a separate publication thread. The actual question is exclusive event certificates, not necessarily exclusive register amplitudes. Keep existing native theorems, analytical comparisons and new research targets separate. Previous conversational simulations and numbers are leads, not independently reproduced evidence.

### 14.1. From energy fractions to phase differences, then to event times (E-W2/W3/W4/W5/W6/W7)

Let w_L,w_R >= 0, w_L+w_R=1 be the normalized energy weights, with positive total energy as in section 3. In a classical real realization define theta_i=arccos(sqrt(w_i)) in [0,pi/2]. The elementary comparison identity is

$$\theta_L+\theta_R=\pi/2,\qquad \theta_R-\theta_L=\arcsin(w_L-w_R).$$

Proof: cos(2 theta_L)=2w_L-1; the angle pi/2-2 theta_L belongs to the principal arcsine range. In the example (w_L,w_R)=(16/25,9/25) the difference is arcsin(7/25), about 0.283794 radians. This is a geometric reparameterization of squared magnitudes and loses signed phase information. Neither theta_i nor its difference is yet an actual arrival time. For a common positive constant angular velocity omega and compatible starting phase, direction and target crossing, the corresponding conditional delay is (theta_R-theta_L)/omega. For differing speeds or winding numbers this formula need not hold. A greater weight giving a smaller angle is not a derived first-event law.

**Existing native obstruction.** GenesisDRPProtectedBridge proves ff_drp_register_all_energy_histories_match for the actual genuine and precursor registers under every specified protected round and cut. ff_drp_register_same_energy_different_lag gives equal register energies but lag +1 versus -1 after successor rounds. This lag is a signed pairing/correlation, not itself elapsed time. The FixedLag module further supplies exact two-step pairing, a global invariant, local tail increments and a defect ledger. Thus even complete energy histories do not generally reconstruct the temporal/coherence information required by a local event criterion. In particular a timing predictor which factors through that common energy-history read cannot distinguish these two histories. To exclude a predictor of first-event times themselves, additionally demonstrate different actual first-event times on equal-history inputs. Do not equate correlation nonidentifiability with a proved arrival-time difference.

**Clock bridge already present.** The native O4GlobalClock endpoints give a sharp commutator energy-norm bound and squared action scale. The classical comparison FoilChordClock defines tau_n=4 sqrt((1-lambda_n)lambda_n) as a chord size, floor(t/tau_n) as a count and proves convergence to the chart rotation flow with an actual distance calibration. FoilChordClockRate proves an explicit error bounded by 4/(n+2)+4T/[3(n+2)^2] for 0<=t<=T. These results concern a specific comparison realization, not a physical clock or universal O4 time additivity. Verify current comparison host/CL-10 evidence before paper release. Bind the actual detector evolution to this clock or establish a distinct justified clock; don't substitute an unrelated angle or time parameter.

**Required proof for any new completed temporal claim.** Find or formalize the phase-difference identity in the appropriate compatible scalar realization, with domain/endpoints; bind the actual signed chart and the actual clock to an independently specified response crossing. For a common trajectory, define first eligible hit T_i and show existence, uniqueness or explicit no-hit/tie cases. Establish a genuine relation between the energy fractions and a *derived* time difference, or construct counterexamples. A threshold chosen to fit desired probabilities is a foil. Distinguish the deterministic race argmin(T_i), which merely favors one channel for fixed parameters, from a frequency law. At equal weights the simple angles coincide, so timing alone cannot give a total swap-equivariant single label. Check recurrence, multiple crossings, finite timing resolution and phase perturbations. To obtain a robust first event, show that the uncertainty/approximation bound is smaller than the actual positive crossing margin, not just small in isolation.

### 14.2. Native layered detector structure and inverse-Galton question (E-W1/W2/W3/W4/W5/W9)

The Phase 3.0203 FoilLayeredEnergy module already provides a concrete recursive binary layering of arbitrary finite channel lists. Let L be the duplicate-free list of actual orthogonal arms, f(i) their coefficients, code(i) a Boolean label, and c,s native half-turn coefficients with c^2+s^2=1. The branch map is

$$f_b(i)=\begin{cases}c f(i),& code(i)=b,\\s f(i),& code(i)\ne b.\end{cases}$$

The native channel balance gives f_0(i)^2+f_1(i)^2=f(i)^2. The actual arm-list theorem lifts this to E(X_0)+E(X_1)=E(X), including native choices ffMCHalf. The recursive ffLayerLeafMass and ff_layer_all_leaves_balance prove exact total leaf-energy conservation for any finite list of codes. This is already a native layered energy ledger and belongs in the completed-result inventory as a precisely scoped new chain unit within E-W9 (and cross-reference E-W1). It does not construct an interacting physical cascade: the branch charts are computed separately and a joint embedding, local dynamics, inter-layer delays and persistence remain to be established. In particular, if c,s and f(i) are all nonzero, every finite leaf has a nonzero coefficient for i by iterated multiplication (elementary analytical consequence, search exact native endpoint); mere depth cannot produce exclusive support. This is a direct negative test of passive layering, not a no-go for all coupled cascades.

For a finite path of branch bits the leaf coefficient is a product of the successive local factors times f(i). The corresponding energy is the product of their squares times f(i)^2; this is an analytical expansion of the recursive definition, with induction endpoint search pending. It gives energy fractions on branches, not per-event probability factors. A Galton interpretation based on stochastic branch choices assumes a sampling law; an inverse-Galton interpretation requires the actual recombination map and preserved phase/orthogonality data. Reversing the full coherent response is not the same as reversing the coarse energy ledger. Energy-only recombination may be noninjective, so do not equate a tree of energy weights with a deterministic record decoder.

FoilSiblingChartEnergy provides the actual nonorthogonal sibling chart Gram read, proportional to P f(j)-sum_i f(i), and energy proportional to P sum_i f(i)^2-(sum_i f(i))^2 (with native r249P, r249M and rational coefficients as specified). It is distinct from the orthogonal arm-list model. This gives a concrete test of shared parent/child geometry rather than assuming independent layers; check collective cancellation and normalization at full sibling sets. FoilAxisEnergyExclusion gives an invariant-based obstruction to reaching a single arm under the specified fixed sweep and stated separation hypotheses. Do not carry the unweighted coefficient-sum invariant of an abstract comparison into that actual sweep.

**Research target.** Construct an actual hierarchy of detector cells from parent/child response geometry, with compatible regional projection maps, source/parent energy ledger, inter-layer transport and layer-specific response time. Distinguish nested spatial supports, sequential dynamical stages and alternative branches; a list of code maps alone is not all three. Test two and three levels with two and three output channels before general induction. Determine whether the first eligible event at a child changes the parent resource or coupling in a way that precludes competing events while preserving the complete global ledger. Derive event certificates bottom-up and check persistence, no-hit and tie cases at every level. Prove compositional consistency under splitting/merging/refining a detector element; do not assume arbitrary tensor independence. A stronger success would derive hierarchical event timing and its relation to weights from a common actual interaction, not impose both a winner and a layer-depth clock.

### 14.3. Revisit energy transfer versus angular fluctuations (E-W4/W5/W6/W7/W8)

Earlier exploratory comparison models considered energy-neutral pair exchange with absorption at a zero-energy boundary, versus angular diffusion on a unit circle. These are comparison hypotheses, not native mechanisms. Preserve the distinction because the two can predict different selection fractions. As an elementary comparison, for w in [0,1] an absorbed driftless energy diffusion with generator (sigma^2/2)d^2/dw^2 has exit probability w at 1 and mean exit time w(1-w)/sigma^2 for constant sigma>0; both follow from the corresponding boundary-value equations, conditional on that diffusion and absorption law. For driftless angular Brownian motion on [0,pi/2] absorbed at endpoints, the probability of exit at angle 0 from theta is 1-2theta/pi, not generally cos^2(theta). Neither driftlessness in energy, absorption, nor a noise law follows from the native response. Re-derive such assumptions or reject them. Earlier discrete-transfer simulation claims must be recovered and reproduced against their actual code/seed/step rule before citing any run count or bound. No numerical experiment was performed in this documentation change.

The actual FoilThermalTurn module proves a distinct native identity: for equal algebraic weighting of opposite rotation signs, and A^2+B^2=1, the mean squared first coordinate changes by

$$\tfrac12[(Ax-By)^2+(Ax+By)^2]-x^2=B^2(y^2-x^2).$$

Thus this symmetric sign average drives unequal squared amplitudes toward balance rather than giving a zero-drift energy fraction. Equal weighting here is a specified algebraic average, not a derived stochastic distribution. For a nonzero mixing coefficient and unequal energies it supplies a counterexample to a naive identification of native symmetric rotations with the driftless energy-exchange model. Test actual phase dynamics, correlated sign histories and shared-resource couplings before proposing martingale behavior. For genuine autonomous event statistics, demonstrate whether an invariant/martingale or a deterministic time-frequency theorem actually follows, with stopping/recurrence/termination assumptions justified. A comparison diffusion giving Born-like exit fractions is not a solution of E-W5.

### 14.4. Integration with the nine research units and canonical handoff

| Unit | Temporal/layered addition |
|---|---|
| E-W1 | Derive actual parent/child coupled resource geometry, not only independent recursive branch mass. |
| E-W2 | Bind lag and signed-phase observables; test whether energy-history fibres support the actual temporal dynamics. |
| E-W3 | Retain normalization proof; derive layer budgets and a real event capacity, distinguishing energy from event thresholds. |
| E-W4 | Compare native symmetric rotation drift against driftless energy exchange; derive genuine inter-layer feedback. |
| E-W5 | Prove first eligible hit existence, no ties/multiple events, persistence and parent/child exclusion over the entire trial. |
| E-W6 | Prove actual time/count/frequency law; compare energy and angular absorption only as separate hypotheses. |
| E-W7 | Bind chord-clock comparison and exact angle identity to actual event times, with finite-error/limit stability and clock assumptions. |
| E-W8 | Extend scoped no-go matrix by equal-energy-history/different-lag, passive finite-layer coexistence, and balanced timing ties. |
| E-W9 | Register actual native layered conservation and sibling Gram geometry; construct or exclude coherent nested multi-channel competition. |

Search the current canonical catalogue and existing obligations before assigning P/CL identifiers. Separate the already native layered conservation and lag theorems from the proposed proof of a shared interacting cascade and from comparison-layer timing theorems. Existing CL-10 and actual O4/continuum and counting obligations must be checked, not duplicated. For any proposed completed claim whose native or compatible comparison endpoint is missing, create the exact required proof under the existing gate; open extensions do not block narrower already proved profiles. Priority: source-bound layered/lag inventory and actual timing interface, then a small coupled hierarchical first-hit example or counterexample, then statistical validation. The earlier W1–W9 dependency order is retained.

### 14.5. Source-bound reuse evidence

The following sources were inspected for named declarations and signatures at the snapshot facf9e65b24f771e8dadb3c16e281c9ef1112b11. All listed blob hashes were checked against the publication parent. The source checks do not constitute a new Lean build, a fresh host comparison validation, an independent review, a complete catalogue replay or a newly completed theorem.

- [GenesisDRPProtectedBridge.lean](https://github.com/antaris82/CNNA-Research/blob/facf9e65b24f771e8dadb3c16e281c9ef1112b11/PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean) (blob `ac8df2701d20e24527405f4954e35379fe08e990`): `ff_drp_register_all_energy_histories_match`, `ff_drp_register_same_energy_different_lag`, `ff_drp_register_lag_separates`.
- [GenesisDRPFixedLag.lean](https://github.com/antaris82/CNNA-Research/blob/facf9e65b24f771e8dadb3c16e281c9ef1112b11/PHASE_III/Phase3_0186/GenesisDRPFixedLag.lean) (blob `7f2de24823b1f7ea25440c2b03438a518ef4be4a`): `ff_drp_lag_two_global_invariant`, `ff_drp_fixed_tail_score_exact`, `ff_drp_fixed_tail_lag_increment`, `ff_drp_lag_fixed_after_two_balance`.
- [FoilO4GlobalClock.lean](https://github.com/antaris82/CNNA-Research/blob/facf9e65b24f771e8dadb3c16e281c9ef1112b11/PHASE_III/Phase3_0201/FoilO4GlobalClock.lean) (blob `14992ded29985ef792b360af797c139ebc6467bc`): `ff_o4_global_energy_norm_bound`, `ff_o4_action_scale_squared`, `ff_o4_action_scale_sharp`.
- [FoilLayeredEnergy.lean](https://github.com/antaris82/CNNA-Research/blob/facf9e65b24f771e8dadb3c16e281c9ef1112b11/PHASE_III/Phase3_0203/FoilLayeredEnergy.lean) (blob `0603d3d0a650623eddd76c4639bf5bf2ca8effed`): `ffLayerBranch`, `ffLayerLeafMass`, `ff_layer_channel_balance`, `ff_layer_arm_energy_balance`, `ff_layer_native_coefficients_balance`, `ff_layer_all_leaves_balance`.
- [FoilSiblingChartEnergy.lean](https://github.com/antaris82/CNNA-Research/blob/facf9e65b24f771e8dadb3c16e281c9ef1112b11/PHASE_III/Phase3_0203/FoilSiblingChartEnergy.lean) (blob `f9ead6a038a572c388640ffced82f7c6430b4e7a`): `ff_mc_sibling_chart_gram_read`, `ff_mc_sibling_chart_energy`.
- [FoilThermalTurn.lean](https://github.com/antaris82/CNNA-Research/blob/facf9e65b24f771e8dadb3c16e281c9ef1112b11/PHASE_III/Phase3_0203/FoilThermalTurn.lean) (blob `a318230f0b109b3356652f9d21ec6f19f44530b0`): `ff_turn_chart_rotation`, `ff_turn_symmetric_energy_sum`, `ff_turn_symmetric_mean_drift`, `ff_turn_native_double_coefficients`.
- [FoilAxisEnergyExclusion.lean](https://github.com/antaris82/CNNA-Research/blob/facf9e65b24f771e8dadb3c16e281c9ef1112b11/PHASE_III/Phase3_0203/FoilAxisEnergyExclusion.lean) (blob `9a9ce4d4253beb92caff9d68f1348b3d1f4d5764`): `ff_mc_native_iterate_energy`, `ff_mc_native_axis_energy_exclusion`, `ff_mc_native_single_exclusion`.
- [FoilChordClock.lean](https://github.com/antaris82/CNNA-Research/blob/facf9e65b24f771e8dadb3c16e281c9ef1112b11/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilChordClock.lean) (blob `9cdc216068ae9c21ebca5fa2f0fe63b6cf79f77a`): `chord_norm`, `chord_clock_bracket`, `chord_clock_flow`, `actual_chord_calibration`, `actual_chord_clock_limit`.
- [FoilChordClockRate.lean](https://github.com/antaris82/CNNA-Research/blob/facf9e65b24f771e8dadb3c16e281c9ef1112b11/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilChordClockRate.lean) (blob `75cb71c51545e199d29d46425dae3b1f37f867d4`): `probe_chord_clock_explicit`.

## 15. First research candidates — conditional exclusive counters and passive-layer obstruction

[Research attack and unsealed drafts](PAPER_E_CANDIDATES/2026-12-14/REPORT.md), owner requested 2026-12-14: EW-C1 finite passive-layer support invariance; EW-C2 complementary rational residue class, count discrepancy and conditional nested cascade; EW-C3 actual energy-history/lag no-factor. Exact arithmetic checks: 111150 single-counter updates and 20480 root activations in five hierarchical cases, with 300 threshold-collision negative controls. The mathematical counter construction is conditional on complementary seeds, supplied energy increments, and (for nesting) root activation/child gating. No native physical selector or stochastic law is derived. Three unbuilt Lean drafts and reproducible comparison test are staged outside the production/claim directories until exact canonical registration and independent host validation. Existing sealed candidates, role rules and narrower releases are unchanged.

### Canonical handoff (2026-12-14)

EW-C1 → CL-90 (finite passive-layer support/read); EW-C2 → CL-91 (complementary QStar counters, invariant rational seed and count discrepancy); EW-C3 → CL-92 (actual full-energy-history lag obstruction). These are open native proof obligations, not ready candidates or review approvals. Their exact targets and evidence are in the canonical author delta `ce142026d90c42b69529ac3ef1290001`. The eligible Dot/Claude author must reserve, adopt/correct and validate the draft before sealing; the conditional hierarchy and actual response realization remain separately scoped research extensions. Existing reserved work and released profiles are unchanged.
