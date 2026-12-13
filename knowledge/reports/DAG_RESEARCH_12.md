# Unified Research 12 — DAG-guided inventory and scoped literature ledger
Collection only. All 3007 registered source hashes verified. Existing native HOST_0206 export, no local Lean replay. Ranking computed on constant-level T/V reachability independently of static imports. Whole-module theorem closures are ranking upper bounds, not semantic review. Ledger v2: all 35 source rows stored in SQLite with original read status and scoped crosswalk. No priority claim, no new audit or mathematical implementation.
## Ranking before the selected anchors
| Module | Public theorems | Unanchored imports | Unanchored kernel modules | Outside previous closure | Outside import |
|---|---:|---:|---:|---:|---:|
| Phase3_0060.OmegaDefectBridge | 5 | 729 | 343 | 7 | 0 |
| Rootless_Global.G66ExactFiniteBranchSeries | 5 | 13 | 11 | 7 | 0 |
| Phase3_0091.HurwitzBounds | 1 | 705 | 329 | 6 | 0 |
| Phase3_0132.ResolutionSum | 6 | 743 | 276 | 6 | 0 |
| Phase3_0096.TransportDefect | 2 | 533 | 273 | 6 | 0 |
| Rootless_Global.G451HaarBlockDtNBridge | 2 | 378 | 138 | 6 | 0 |
| Rootless_Global.G165HistoryHaarFiniteCoverBridge | 1 | 123 | 41 | 6 | 0 |
| Rootless_Global.G393SectorAdaptiveMean | 3 | 281 | 22 | 6 | 0 |
| LocalGlobalBridge.G35PfullProjectionComparison | 3 | 68 | 20 | 6 | 0 |
| Rootless_Global.G28TwoForwardIndependentUniqueness | 3 | 18 | 15 | 6 | 0 |
| Phase3_0160.GenesisCorrectionCertificate | 8 | 836 | 334 | 5 | 0 |
| Phase3_0057.KappaMonotonicity | 4 | 704 | 328 | 5 | 0 |

## P103 — Covariant defects of actual ambient pair shifts
The ambient lift fixes the orthogonal residual and is an isometry with left inverse. Its backward operator is the adjoint. D_T=I-TT* is the realized head mask of two real coordinates. For adjoint pairs D_(TU)=D_T+T D_U T*; the actual double-step terms are orthogonal. Rotation conjugacy transports the defect. Marking holonomy cannot map a nonzero marked member into the specified realized pair space. Classical corollary: for the actual pair shift D_(T^n) is the sum of n orthogonal translated head projections, real rank 2n.
**Scope:** Named Omega completion and selected realized pair space; not a claim that the shift is a surjective unitary or an arbitrary physical irreversible evolution. General n identity analytic by induction; native two-step identity. No new proof obligation.
### Source-bound anchors
- `LocalStar.Rootless.p3bh_lift_residual` — `PHASE_III/Phase3_0058/AmbientShift.lean:29-35`
- `LocalStar.Rootless.p3bh_lift_pair` — `PHASE_III/Phase3_0058/AmbientShift.lean:45-48`
- `LocalStar.Rootless.p3bh_ambient_shift_pair` — `PHASE_III/Phase3_0058/AmbientShift.lean:59-60`
- `LocalStar.Rootless.p3bh_ambient_back_shift` — `PHASE_III/Phase3_0058/AmbientShift.lean:62-63`
- `LocalStar.Rootless.p3bh_ambient_shift_not_surjective` — `PHASE_III/Phase3_0058/AmbientShift.lean:74-79`
- `LocalStar.Rootless.p3bh_ambient_shift_fix_complement` — `PHASE_III/Phase3_0058/AmbientShift.lean:86-98`
- `LocalStar.Rootless.p3bi_image_iff` — `PHASE_III/Phase3_0059/ShiftDefect.lean:124-141`
- `LocalStar.Rootless.p3bi_defect_coordinates` — `PHASE_III/Phase3_0059/ShiftDefect.lean:164-184`
- `LocalStar.Rootless.p3bi_back_kernel_iff` — `PHASE_III/Phase3_0059/ShiftDefect.lean:186-211`
- `LocalStar.Rootless.p3bi_ambient_adjoint` — `PHASE_III/Phase3_0059/AmbientShiftLaws.lean:39-42`
- `LocalStar.Rootless.p3bi_ambient_defect_orthogonal` — `PHASE_III/Phase3_0059/AmbientShiftLaws.lean:58-62`
- `LocalStar.Rootless.p3bjDefect` — `PHASE_III/Phase3_0060/DefectTransport.lean:14-14`
- `LocalStar.Rootless.p3bj_adjoint_image_idem` — `PHASE_III/Phase3_0060/DefectTransport.lean:26-27`
- `LocalStar.Rootless.p3bj_defect_orthogonal` — `PHASE_III/Phase3_0060/DefectTransport.lean:43-47`
- `LocalStar.Rootless.p3bj_defect_comp` — `PHASE_III/Phase3_0060/DefectTransport.lean:49-61`
- `LocalStar.Rootless.p3bj_defect_transport` — `PHASE_III/Phase3_0060/DefectTransport.lean:74-84`
- `LocalStar.Rootless.p3bj_defect_twist_covariance` — `PHASE_III/Phase3_0060/DefectTransport.lean:105-110`
- `LocalStar.Rootless.p3bj_omega_shift_defect` — `PHASE_III/Phase3_0060/OmegaDefectBridge.lean:21-27`
- `LocalStar.Rootless.p3bj_omega_shift_defect_twice` — `PHASE_III/Phase3_0060/OmegaDefectBridge.lean:29-32`
- `LocalStar.Rootless.p3bj_omega_shift_defect_orthogonal_twice` — `PHASE_III/Phase3_0060/OmegaDefectBridge.lean:34-36`
- `LocalStar.Rootless.p3bj_rotated_shift_defect` — `PHASE_III/Phase3_0060/OmegaDefectBridge.lean:38-53`
- `LocalStar.Rootless.p3bj_marking_holonomy_realized_zero` — `PHASE_III/Phase3_0060/OmegaDefectBridge.lean:55-61`

## P104 — Recursive Thevenin branch profiles with pinned interiors
The abstract finite branch grammar terminal/extend/merge, plus pinned interior junctions, carries a rational quadratic profile E(x)=r+c(x-a)^2. Independent parallel merging adds conductances and retains weighted variance as residual. Extension by a primitive unit edge has unique optimal node z=(x+ca)/(1+c) and effective conductance c/(1+c) with unchanged source/residual. Pinned node at a retains descendants energy at a as residual. Positive conductance and nonnegative residual are proved for the pinned grammar; G66 proves exact extension energy, min and pinned uniqueness. This complements actual terminal-hull free-response theorems.
**Scope:** Abstract branch grammar: source comment G62 explicitly separates geometric identification with an actual Omega hull. Search of all registered sources for the two profile names yields G60/G62/G63/G64/G66 (and audit references); no direct profile-to-actual-hull end-point located. Existing G81-G101 actual free-response route is separate. No claim that a general native solver is missing. No new implementation.
### Source-bound anchors
- `LocalStar.Rootless.omegaTheveninEnergy` — `GlobalOmega/FreeResponse/Rootless_Global/G57TheveninParallelProfiles.lean:15-17`
- `LocalStar.Rootless.omegaParallelProfile_energy` — `GlobalOmega/FreeResponse/Rootless_Global/G57TheveninParallelProfiles.lean:36-58`
- `LocalStar.Rootless.omegaSeriesOptimalNode_formula` — `GlobalOmega/FreeResponse/Rootless_Global/G58TheveninSeriesStep.lean:88-97`
- `LocalStar.Rootless.omegaSeriesEffectiveConductance_spec` — `GlobalOmega/FreeResponse/Rootless_Global/G58TheveninSeriesStep.lean:103-113`
- `LocalStar.Rootless.omegaParallelTwo_energy` — `GlobalOmega/FreeResponse/Rootless_Global/G59TwoBranchTheveninAlgebra.lean:26-39`
- `LocalStar.Rootless.omegaFiniteBranchProfile_pos` — `GlobalOmega/FreeResponse/Rootless_Global/G60FiniteTheveninTreeGrammar.lean:30-44`
- `LocalStar.Rootless.omegaFiniteBranch_merge_energy` — `GlobalOmega/FreeResponse/Rootless_Global/G60FiniteTheveninTreeGrammar.lean:53-66`
- `LocalStar.Rootless.omegaPinnedJunction_energy` — `GlobalOmega/FreeResponse/Rootless_Global/G61PinnedJunctionProfiles.lean:17-25`
- `LocalStar.Rootless.omegaPinnedBranchProfile_pos` — `GlobalOmega/FreeResponse/Rootless_Global/G62PinnedFiniteBranchGrammar.lean:33-48`
- `LocalStar.Rootless.omegaPinnedBranch_pinned_energy` — `GlobalOmega/FreeResponse/Rootless_Global/G62PinnedFiniteBranchGrammar.lean:57-72`
- `LocalStar.Rootless.omegaPinnedBranch_merge_energy` — `GlobalOmega/FreeResponse/Rootless_Global/G62PinnedFiniteBranchGrammar.lean:74-86`
- `LocalStar.Rootless.omegaPinnedIndependentSeries_min` — `GlobalOmega/FreeResponse/Rootless_Global/G63PinnedIndependentJunctionMin.lean:15-25`
- `LocalStar.Rootless.omegaPinnedIndependentSeries_unique` — `GlobalOmega/FreeResponse/Rootless_Global/G63PinnedIndependentJunctionMin.lean:27-64`
- `LocalStar.Rootless.omegaPinnedBranchProfile_admissible` — `GlobalOmega/FreeResponse/Rootless_Global/G64PinnedProfilePositivity.lean:49-101`
- `LocalStar.Rootless.omegaPinnedBranch_energy_nonneg` — `GlobalOmega/FreeResponse/Rootless_Global/G64PinnedProfilePositivity.lean:103-108`
- `LocalStar.Rootless.omegaSeriesReducedProfile_exact_min` — `GlobalOmega/FreeResponse/Rootless_Global/G65ExactSeriesEnergy.lean:134-146`
- `LocalStar.Rootless.omegaFiniteBranch_extend_energy` — `GlobalOmega/FreeResponse/Rootless_Global/G66ExactFiniteBranchSeries.lean:9-18`
- `LocalStar.Rootless.omegaFiniteBranch_extend_min` — `GlobalOmega/FreeResponse/Rootless_Global/G66ExactFiniteBranchSeries.lean:20-25`
- `LocalStar.Rootless.omegaPinnedBranch_extend_energy` — `GlobalOmega/FreeResponse/Rootless_Global/G66ExactFiniteBranchSeries.lean:27-36`
- `LocalStar.Rootless.omegaPinnedBranch_extend_min` — `GlobalOmega/FreeResponse/Rootless_Global/G66ExactFiniteBranchSeries.lean:38-44`
- `LocalStar.Rootless.omegaPinnedBranch_extend_unique` — `GlobalOmega/FreeResponse/Rootless_Global/G66ExactFiniteBranchSeries.lean:46-53`

## P105 — Shell projection energy as a Hurwitz-square sum
On the actual selected singleton shell mode A, kappa = 2 E(PA,PA), E(A,A)=1/2, hence kappa is retained energy fraction. It is the limit of twice the shell coefficient square sums by the actual Parseval identity, independent of root, child, word and test child at fixed b. Its exact shift law and strict decrease are native. The Hurwitz partial sum is S_n=sum_{i<n}1/(b+i+3)^2, with Z=kappa+1/[2(b+2)], R_n=1/[2(b+n+2)]; S_n+R_n<=Z<=S_n+2R_n. In compatible classical scalar realization Z=zeta(2,b+3). At b=0 this gives kappa=pi^2/6-3/2; this last closed form is classical, not a native pi theorem.
**Scope:** Shell projection energy, not the earlier eigenvalue counting zeta of a fixed-arity Haar operator. Index b means arity b+2, not arity b. Bounds and independence are native named-limit endpoints. No assertion concerning Riemann zeta zeros, physical constants or a new special-function identity.
### Source-bound anchors
- `LocalStar.Rootless.p3bfShellSquare` — `PHASE_III/Phase3_0056/ShellCoefficients.lean:20-22`
- `LocalStar.Rootless.p3bf_shell_coefficient_square` — `PHASE_III/Phase3_0056/ShellCoefficients.lean:53-77`
- `LocalStar.Rootless.p3bf_double_shell_square` — `PHASE_III/Phase3_0056/ShellSeries.lean:39-70`
- `LocalStar.Rootless.p3bf_double_shell_bound` — `PHASE_III/Phase3_0056/ShellSeries.lean:83-100`
- `LocalStar.Rootless.p3bf_partial_formula` — `PHASE_III/Phase3_0056/ShellSeries.lean:108-120`
- `LocalStar.Rootless.p3bf_partial_tail` — `PHASE_III/Phase3_0056/ShellSeries.lean:145-163`
- `LocalStar.Rootless.p3bfKappa` — `PHASE_III/Phase3_0056/ShellLimit.lean:16-16`
- `LocalStar.Rootless.p3bf_kappa_energy_ratio` — `PHASE_III/Phase3_0056/ShellLimit.lean:18-20`
- `LocalStar.Rootless.p3bf_kappa_partial_as_parseval` — `PHASE_III/Phase3_0056/ShellLimit.lean:22-28`
- `LocalStar.Rootless.p3bf_kappa_parseval` — `PHASE_III/Phase3_0056/ShellLimit.lean:30-36`
- `LocalStar.Rootless.p3bf_kappa_tail` — `PHASE_III/Phase3_0056/ShellLimit.lean:38-59`
- `LocalStar.Rootless.p3bf_kappa_converges` — `PHASE_III/Phase3_0056/ShellLimit.lean:61-73`
- `LocalStar.Rootless.p3bf_inv_square_series_converges` — `PHASE_III/Phase3_0056/ShellLimit.lean:93-103`
- `LocalStar.Rootless.p3bf_kappa_independent` — `PHASE_III/Phase3_0056/ShellLimit.lean:107-109`
- `LocalStar.Rootless.p3bg_kappa_step` — `PHASE_III/Phase3_0057/KappaMonotonicity.lean:35-50`
- `LocalStar.Rootless.p3bg_kappa_succ_lt` — `PHASE_III/Phase3_0057/KappaMonotonicity.lean:52-61`
- `LocalStar.Rootless.p3cn_hurwitz_partial_identification` — `PHASE_III/Phase3_0090/HurwitzComparison.lean:11-12`
- `LocalStar.Rootless.p3cn_hurwitz_square_limit` — `PHASE_III/Phase3_0090/HurwitzComparison.lean:14-20`
- `LocalStar.Rootless.p3cn_hurwitz_square_unique` — `PHASE_III/Phase3_0090/HurwitzComparison.lean:22-25`
- `LocalStar.Rootless.p3co_hurwitz_enclosure` — `PHASE_III/Phase3_0091/HurwitzBounds.lean:14-23`

## P106 — Exhaustive resolution windows and additive ring energy
On the named completion, diagonal windows C_n=P_outer(n)-P_inner(n) are orthogonal projections, nested in the stated monotone diagonal. C_n absorbs C_m for m<=n. Exact orthogonal increment energy E(C_n x)-E(C_m x)=E(C_n x-C_m x). The prefix telescopes from C_0 and E(x) is prefix plus explicit rest. For each x,k there is N with E(x) minus prefix <= 2 eps(k) for all n>=N. Same-arity exhaustion also exists in its separate family; centered window energy covariant under height translation. Unit inputs give a normalized nonnegative resolution-energy ledger.
**Scope:** State-dependent quantified modulus on actual named completion, not a uniform operator-norm bound, no measurement outcome selection or probabilistic interpretation. Distinct from fixed sector W of P98 and adaptive uniform cylinder collision budget P95.
### Source-bound anchors
- `LocalStar.Rootless.p3egHost_diagonal_nested` — `PHASE_III/Phase3_0130/MonotoneDiagonal.lean:75-78`
- `LocalStar.Rootless.p3egHost_diagonal_monotone` — `PHASE_III/Phase3_0130/MonotoneDiagonal.lean:80-84`
- `LocalStar.Rootless.p3egHost_diagonal_exhaustion` — `PHASE_III/Phase3_0130/MonotoneDiagonal.lean:86-103`
- `LocalStar.Rootless.p3eh_diagonal_absorption` — `PHASE_III/Phase3_0130/WindowTransport.lean:31-35`
- `LocalStar.Rootless.p3eh_centered_transport` — `PHASE_III/Phase3_0130/WindowTransport.lean:40-47`
- `LocalStar.Rootless.p3ehHost_nested_energy_split` — `PHASE_III/Phase3_0131/WindowEnergy.lean:37-48`
- `LocalStar.Rootless.p3ehHost_diagonal_energy_split` — `PHASE_III/Phase3_0131/WindowEnergy.lean:50-55`
- `LocalStar.Rootless.p3ehHost_diagonal_energy_monotone` — `PHASE_III/Phase3_0131/WindowEnergy.lean:57-63`
- `LocalStar.Rootless.p3ei_window_pythagoras` — `PHASE_III/Phase3_0131/ResolutionEnergy.lean:16-20`
- `LocalStar.Rootless.p3ei_window_energy_deficit` — `PHASE_III/Phase3_0131/ResolutionEnergy.lean:27-33`
- `LocalStar.Rootless.p3ei_diagonal_energy_exhaustion` — `PHASE_III/Phase3_0131/ResolutionEnergy.lean:35-46`
- `LocalStar.Rootless.p3ei_same_arity_energy_exhaustion` — `PHASE_III/Phase3_0131/ResolutionEnergy.lean:48-59`
- `LocalStar.Rootless.p3ei_centered_energy_transport` — `PHASE_III/Phase3_0131/ResolutionEnergy.lean:70-75`
- `LocalStar.Rootless.p3eiHost_resolution_step` — `PHASE_III/Phase3_0132/ResolutionStep.lean:23-28`
- `LocalStar.Rootless.p3ejResolutionRing` — `PHASE_III/Phase3_0132/ResolutionSum.lean:17-18`
- `LocalStar.Rootless.p3ej_resolution_ring_nonneg` — `PHASE_III/Phase3_0132/ResolutionSum.lean:20-22`
- `LocalStar.Rootless.p3ej_resolution_prefix` — `PHASE_III/Phase3_0132/ResolutionSum.lean:24-38`
- `LocalStar.Rootless.p3ej_resolution_prefix_rest` — `PHASE_III/Phase3_0132/ResolutionSum.lean:40-46`
- `LocalStar.Rootless.p3ej_unit_prefix_rest` — `PHASE_III/Phase3_0132/ResolutionSum.lean:48-51`
- `LocalStar.Rootless.p3ej_resolution_prefix_bound` — `PHASE_III/Phase3_0132/ResolutionSum.lean:53-56`
- `LocalStar.Rootless.p3ej_resolution_prefix_exhaustion` — `PHASE_III/Phase3_0132/ResolutionSum.lean:58-65`

## P107 — Wave transport compatibility and exact Cayley defect
The normalized wave chart is (p,rx) at spectral rate r^2. The selected transport context identifies a source and target chart with explicit coordinate rotation. For target s != 0 and source energy nonzero, intertwining the two embedded wave steps is equivalent to kr=ls. For u=kr,v=ls the exact energy of their transported difference, multiplied by (1+u^2)(1+v^2), is 4(u-v)^2 times source energy. Thus unequal rates can be exactly matched by rescaled steps; with common nonzero k, positive distinct square roots give a strictly positive defect for nonzero source state.
**Scope:** The theorem is conditional on the specified CNNAWaveTransportContext and target s != 0; it uses rational square rates, not arbitrary spectrum, no universal clock or all-sector transport. Norm-scaled formula classical interpretation of actual native identity. No new obligation.
### Source-bound anchors
- `LocalStar.Rootless.CNNAWaveTransportContext.transport_coordinates` — `PHASE_III/Phase3_0095/ShellWaveTransport.lean:51-54`
- `LocalStar.Rootless.CNNAWaveTransportContext.transport_pair` — `PHASE_III/Phase3_0095/ShellWaveTransport.lean:56-60`
- `LocalStar.Rootless.CNNAWaveTransportContext.transport_intertwines_step` — `PHASE_III/Phase3_0095/ShellWaveTransport.lean:106-112`
- `LocalStar.Rootless.CNNAWaveTransportContext.defect_energy` — `PHASE_III/Phase3_0095/ShellWaveTransport.lean:156-164`
- `LocalStar.Rootless.CNNAWaveTransportContext.transport_step_eq_iff` — `PHASE_III/Phase3_0095/ShellWaveTransport.lean:171-190`
- `LocalStar.Rootless.CNNAWaveTransportContext.transport_cayley_eq_iff` — `PHASE_III/Phase3_0095/ShellWaveTransport.lean:242-254`
- `LocalStar.Rootless.cnnaWaveMode_in_chart` — `PHASE_III/Phase3_0095/WaveChartBridge.lean:34-42`
- `LocalStar.Rootless.CNNAWaveTransportContext.transport_embedded_wave_iff` — `PHASE_III/Phase3_0095/WaveChartBridge.lean:83-93`
- `LocalStar.Rootless.CNNAWaveTransportContext.transport_embedded_wave_defect_energy` — `PHASE_III/Phase3_0095/WaveChartBridge.lean:95-107`
- `LocalStar.Rootless.p3cs_cayley_gap_closed` — `PHASE_III/Phase3_0095/WaveTransportGap.lean:7-18`
- `LocalStar.Rootless.CNNAWaveTransportContext.p3ct_transport_wave_scaled_defect` — `PHASE_III/Phase3_0096/TransportDefect.lean:13-26`

## P108 — Haar energy pairing equals the limiting sector current
G449 realizes the finite Haar spectral energy pairing. For a balanced child amplitude A on a word u of depth d and arbitrary finite test p, the Haar block energy pairing is (1-1/q) sum_c A_c p(c::u), independent of d in these coordinates. G350 supplies the limiting sector DtN operator with positive coefficient 1-1/q and bijectivity, plus bilinear, basis and matrix-entry convergence. G451 identifies this exact pairing with limiting current and proves convergence of finite sector DtN forms to it. G450 supplies coherent finite lift, linearity and polarized energy.
**Scope:** q=b+2 and zero-sum A; finite rational test potential and the specified sector model. Depth independence follows from exact product of Haar spectral weight and cylinder measure; not an identification of all global boundary domains or all effective geometries. Existing native bridge, not a new formal obligation.
### Source-bound anchors
- `LocalStar.Rootless.omegaHaarSpectralPot_block` — `Interfaces/LocalGlobalBridge/Rootless_Global/G449FiniteHaarEnergyOperator.lean:76-92`
- `LocalStar.Rootless.omegaHaarFiniteEnergyPair_block_test` — `Interfaces/LocalGlobalBridge/Rootless_Global/G449FiniteHaarEnergyOperator.lean:121-126`
- `LocalStar.Rootless.omegaHaarWeightedPair_block_test` — `Interfaces/LocalGlobalBridge/Rootless_Global/G449FiniteHaarEnergyOperator.lean:128-154`
- `LocalStar.Rootless.omegaHaarFiniteEnergyPair_amplitude_test` — `Interfaces/LocalGlobalBridge/Rootless_Global/G449FiniteHaarEnergyOperator.lean:156-172`
- `LocalStar.Rootless.omegaHaarFiniteLift_energy_pair` — `Interfaces/LocalGlobalBridge/Rootless_Global/G449FiniteHaarEnergyOperator.lean:211-217`
- `LocalStar.Rootless.omegaHaarFiniteLift_congr` — `Interfaces/LocalGlobalBridge/Rootless_Global/G450HarmonicLiftCoherence.lean:67-78`
- `LocalStar.Rootless.omegaHaarFiniteLift_add` — `Interfaces/LocalGlobalBridge/Rootless_Global/G450HarmonicLiftCoherence.lean:85-109`
- `LocalStar.Rootless.omegaHaarFiniteLift_polarized_energy` — `Interfaces/LocalGlobalBridge/Rootless_Global/G450HarmonicLiftCoherence.lean:111-122`
- `LocalStar.Rootless.omegaSectorDtNLimitOperator_is_rootInflow` — `Interfaces/LocalGlobalBridge/Rootless_Global/G350SectorDtNLimitOperator.lean:16-26`
- `LocalStar.Rootless.omegaSectorDtNLimitCoefficient_pos` — `Interfaces/LocalGlobalBridge/Rootless_Global/G350SectorDtNLimitOperator.lean:59-62`
- `LocalStar.Rootless.omegaSectorDtNLimitOperator_bijective` — `Interfaces/LocalGlobalBridge/Rootless_Global/G350SectorDtNLimitOperator.lean:64-85`
- `LocalStar.Rootless.omegaSectorDtNForms_operator_converges` — `Interfaces/LocalGlobalBridge/Rootless_Global/G350SectorDtNLimitOperator.lean:103-110`
- `LocalStar.Rootless.omegaSectorDtNForms_matrix_entry_converges` — `Interfaces/LocalGlobalBridge/Rootless_Global/G350SectorDtNLimitOperator.lean:126-133`
- `LocalStar.Rootless.omegaHaarBlock_energyPair_sectorCurrent` — `Interfaces/LocalGlobalBridge/Rootless_Global/G451HaarBlockDtNBridge.lean:11-36`
- `LocalStar.Rootless.omegaHaarBlock_energyPair_sectorDtN_converges` — `Interfaces/LocalGlobalBridge/Rootless_Global/G451HaarBlockDtNBridge.lean:38-49`

## Limits
Targeted endpoint and supporting source reading only. Native host hashes refer to the unchanged 0206 baseline, with the slim host replay reported in revision 11. No new kernel proof, no semantic completion of all reachable modules. The ledger crosswalk links named claims, not entire sections. Any old derived topic-search tables remain historical snapshots. Comparison replay CL-10 stays open.

## Counts
```json
{
  "records": 1597,
  "anchors": 4096,
  "proof_obligations": 67,
  "record_anchor_links": 5737,
  "direct_dependencies": 101717,
  "native_theorems": 3479,
  "modules": 813,
  "profiles": 108,
  "selected": 110,
  "new": 107,
  "selected_modules": 35,
  "new_modules": 33,
  "ledger_rows": 35,
  "ledger_links": 61,
  "missing_ledger_links": []
}
```

## Post-update ranking
Native mathematical modules without anchors and outside prior constant closure: 616 -> 573. 1559 native and 474 comparison mathematical/support modules have no own anchors. The post-update rank has 1555 native unanchored mathematical modules with at least one noninternal theorem. Seven roots have a generated/constant module attribution outside the static import closure; no cause claimed. None of the six selected roots has this discrepancy.

| Module | Public theorems | Unanchored imports | Unanchored kernel | Outside closure | Outside import |
|---|---:|---:|---:|---:|---:|
| Rootless_Global.G165HistoryHaarFiniteCoverBridge | 1 | 122 | 41 | 6 | 0 |
| LocalGlobalBridge.G35PfullProjectionComparison | 3 | 68 | 20 | 6 | 0 |
| Rootless_Global.G28TwoForwardIndependentUniqueness | 3 | 18 | 15 | 6 | 0 |
| Phase3_0160.GenesisCorrectionCertificate | 8 | 826 | 331 | 5 | 0 |
| Phase3_0134.SpineTwist | 8 | 740 | 292 | 5 | 0 |
| Phase3_0124.SplitPulse | 11 | 689 | 291 | 5 | 0 |
| Phase3_0134.RegionalGNS | 4 | 742 | 271 | 5 | 0 |
| ConsolidatedR65.ChoiceTailEnergy | 4 | 469 | 27 | 5 | 0 |
| LocalGlobalBridge.G34ArbitraryFourLabels | 10 | 65 | 19 | 5 | 0 |
| Rootless_Global.G243StarTraceUniformGradient | 2 | 33 | 16 | 5 | 0 |
| Rootless_Global.G188ThreeRegionGluing | 17 | 92 | 14 | 5 | 0 |
| Finite_Sign.S5BirthLieClosure | 10 | 124 | 12 | 5 | 0 |
