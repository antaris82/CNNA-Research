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
