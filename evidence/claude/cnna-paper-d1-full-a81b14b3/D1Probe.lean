import Lean
import BridgeAE
import HaarSieveInterval
import HaarSieveProduct
import LocalStar.CompletionClassification
import LocalStar.FinCoercive
import LocalStar.WiredClosedForm
import LocalStar.WiredLimit
import LocalStar.WiredScope
import PaperA_D1
import Phase3_0056.ShellLimit
import Phase3_0057.KappaMonotonicity
import Phase3_0090.HurwitzComparison
import Phase3_0091.HurwitzBounds
import Phase3_0091.SpectralCut
import Phase3_0091.SpectralTrace
import Phase3_0093.DynamicSchur
import Phase3_0094.AdaptiveGreenBudget
import Phase3_0095.GreenOrthogonality
import Phase3_0095.HaarFullMatrix
import Phase3_0098.GreenInformation
import Phase3_0207.CylinderJumpForm
import Phase3_0211.A01ActualR249
import Phase3_0211.A01BinaryCalibration
import Phase3_0211.A01FiniteWitness
import Phase3_0212.C102Split
import Phase3_0212.C103Frame
import Phase3_0212.C103Ledger
import Phase3_0212.C105Obstruction
import Phase3_0212.C109Feeder
import Phase3_0212.C109Trace
import Phase3_0212.C68Optimal
import Phase3_0212.C99Carrier
import Phase3_0212.CL108
import Phase3_0212.CL110Dipole
import Phase3_0212.CL110Flux
import Phase3_0212.CriticalShellMoment
import Phase3_0212.DtNPerturbation
import Phase3_0212.TripodIsospectral
import Phase3_0215.CL113Leverage
import Phase3_0215.CL113Matrix
import Phase3_0215.CL113Quartet
import Phase3_0215.CL113Update
import Phase3_0221.CL188WordPartition
import Phase3_0261.CL288NativeBinaryPhaseCounter
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import Rootless_F0_A0.PrimitiveOmegaCore
import Rootless_Global.G0j22IntrinsicSchurRefinement
import Rootless_Global.G0j24ExteriorEnergyVisibility
import Rootless_Global.G242GreenFourPointInvariant
import Rootless_Global.G444HaarBoundarySpectralEnergy
import Rootless_Global.G449FiniteHaarEnergyOperator
import Rootless_Global.G451HaarBlockDtNBridge
import Rootless_Global.G494RealSectorGlobalDirichlet
import Rootless_Global.G495HaarGlobalDirichlet
import Rootless_Global.G496HaarLiftParameterIndependence
import Rootless_Global.G499HaarCrossSectorMinimum
import Rootless_Global.G57TheveninParallelProfiles
import Rootless_Global.G64PinnedProfilePositivity
import Rootless_Global.G65ExactSeriesEnergy
import Rootless_Global.G690HaarSpectralCounting
import Rootless_Global.G698HaarCriticalCounting
import Rootless_Global.G700HaarPointCapacity
import Rootless_Global.G701HaarCylinderPointVariations
import Rootless_Global.G704HaarPointFormBound
import Rootless_Global.G711HaarSectorMeasureCompatibility
import Rootless_Global.G713HaarDepthResistanceNormalization
import Rootless_Global.G719HaarDiracCore
import Rootless_Global.G720HaarStateDistanceObstruction
import Rootless_Global.G727HaarCriticalJumpMoment
import Rootless_Global.G734GreenOverlapAndDtNInverse
import Rootless_Global.G738GreenHullMetric
import Rootless_Global.G740LabelledHullRealization
import Rootless_Global.G741LabelledDtNReconstruction
open Lean Elab Command
def ns : List Name := [`LocalStar.Rootless.omegaHeight_step,
`LocalStar.Rootless.omega_descend_comp,
`LocalStar.Rootless.r185SubalphabetMass_ratio,
`LocalStar.Rootless.r185CommonChildWeight_incompatible,
`LocalStar.Rootless.omegaParallelProfile_energy,
`LocalStar.Rootless.omegaParallelCentre_unique,
`LocalStar.Rootless.omegaSeriesReducedProfile_energy,
`LocalStar.Rootless.omegaSeriesReducedProfile_exact_min,
`LocalStar.Rootless.omegaPinnedJunction_residual_nonneg,
`LocalStar.Rootless.omegaPinnedBranchProfile_admissible,
`LocalStar.Rootless.omegaNestedChart_schur,
`LocalStar.Rootless.omegaFiniteDtNEntry_nested_schur_exists,
`LocalStar.Rootless.omegaFiniteFreeResponse_exterior_zero,
`LocalStar.Rootless.omegaFiniteFreeResponse_exterior_gap,
`LocalStar.Rootless.r190Green_common_edge_count,
`LocalStar.Rootless.r190DtN_green_column_action,
`LocalStar.Rootless.r190DtN_inverse_recovers_distance,
`LocalStar.Rootless.r194CodeDistance_actual,
`LocalStar.Rootless.r194PrimitiveAdjacent_iff_distance_one,
`LocalStar.Rootless.r196LabelRealizations_unique_isometry,
`LocalStar.Rootless.r197DtN_agreement_iff_terminal_distances,
`LocalStar.Rootless.r197DtN_common_labelled_hull,
`LocalStar.Rootless.c31_inverse_difference,
`LocalStar.Rootless.c31_perturbation_half,
`LocalStar.Rootless.c31_actual_noisy_recovery,
`LocalStar.Rootless.c31_actual_models_coincide,
`LocalStar.Rootless.tripod_terminal_distances,
`LocalStar.Rootless.tripodA_green,
`LocalStar.Rootless.tripodB_green,
`LocalStar.Rootless.tripodA_dtn_eigen,
`LocalStar.Rootless.tripodB_dtn_eigen,
`LocalStar.Rootless.tripod_eigenvectors_orthogonal,
`LocalStar.Rootless.gf110_pairing_actual_hull,
`LocalStar.Rootless.gf110_pairing_actual_cross,
`LocalStar.Rootless.gf110_dipole_support,
`LocalStar.Rootless.gf110_dipole_energy,
`LocalStar.Rootless.gf110_register_distance,
`LocalStar.Rootless.gf110_register_dipole_energy,
`LocalStar.Rootless.omegaGreenFourPointPolarization_distance,
`LocalStar.Rootless.omegaGreenFourPointPolarization_anchor_independent,
`LocalStar.SComplex.c68_optimal_cut_exact,
`LocalStar.SComplex.c68_optimal_exact,
`LocalStar.SComplex.c68_optimal_least,
`LocalStar.Rootless.gf113_rank_one,
`LocalStar.Rootless.gf113_distance_update,
`LocalStar.Rootless.gf113_actual_square_ledger,
`LocalStar.Rootless.gf113_actual_leverage,
`LocalStar.Rootless.gf113_actual_denominator,
`LocalStar.Rootless.gf113_grounded_weighted_solve,
`LocalStar.Rootless.gf113WeightedDtN,
`LocalStar.Rootless.gf113_weighted_dtn_symmetric,
`LocalStar.Rootless.gf113_weighted_dtn_right_inverse,
`LocalStar.Rootless.gf113_weighted_dtn_left_inverse,
`LocalStar.Rootless.gf113_weighted_four_point,
`LocalStar.Rootless.a01_actual_ancestor_hs_certificate,
`LocalStar.Rootless.a01_hs_window_conductance,
`LocalStar.Rootless.a01_fixture_grounded_eq,
`LocalStar.Rootless.a01_response_grounded_left_inverse,
`LocalStar.Rootless.a01_fixture_voltage_drop,
`LocalStar.Rootless.A01.four_point_values,
`LocalStar.Rootless.A01.violates_four_point,
`LocalStar.Wired.wiredR_closed,
`LocalStar.Wired.Rinf_sub_wiredR,
`LocalStar.Wired.wiredR_one,
`LocalStar.Wired.wiredG_tail_bounds,
`LocalStar.Wired.wiredG_converges,
`LocalStar.Wired.dtnMat_converges,
`LocalStar.Wired.dtnInf_psd,
`LocalStar.Wired.wired_ne_unshorted,
`LocalStar.Energy.coercive_bounds,
`LocalStar.Green.completion_source_duality,
`LocalStar.Rootless.omegaHaarEnergyRate_weight,
`LocalStar.Rootless.omegaHaarBlock_energy_rate,
`LocalStar.Rootless.omegaHaarFiniteEnergyPair_amplitude_test,
`LocalStar.Rootless.omegaHaarBlock_energyPair_sectorCurrent,
`LocalStar.Rootless.omegaHaarBlock_energyPair_sectorDtN_converges,
`LocalStar.Rootless.r185FiniteHaarRate_depth,
`LocalStar.Rootless.r181HaarMultiplicity_rate,
`LocalStar.Rootless.r181HaarCumulativeCount_closed,
`LocalStar.Rootless.r181ZetaTwoPartial_closed,
`LocalStar.Rootless.r182Counting_interval,
`LocalStar.Rootless.p3co_inverse_square_mode_read,
`LocalStar.Rootless.p3co_trace_one_count,
`LocalStar.Rootless.p3co_trace_two_closed,
`LocalStar.Rootless.p3cs_haar_full_similarity,
`LocalStar.Rootless.p3cs_haar_inverse_actual_action,
`LocalStar.Rootless.p3cs_haar_ball_trace_count,
`LocalStar.Rootless.p3co_spectral_tail_bound,
`LocalStar.Rootless.p3co_spectral_tail_sharp,
`LocalStar.Rootless.r186Dirac_square,
`LocalStar.Rootless.r186Dirac_symmetric,
`LocalStar.Rootless.r186Dirac_grading,
`LocalStar.Rootless.r186BinaryProjector_metric_unbounded,
`LocalStar.Rootless.r184PointTest_pair,
`LocalStar.Rootless.r184PointTest_energy,
`LocalStar.Rootless.r184PointTest_minimal,
`LocalStar.Rootless.r184PointCylinder_variational,
`LocalStar.Rootless.r184PointCapacity_smallDepth,
`LocalStar.Rootless.r184PointTest_form_bound,
`LocalStar.Rootless.cl35_jump_energy,
`LocalStar.Rootless.cl35_normal_contraction,
`LocalStar.Rootless.cl35_jump_energy_refines,
`LocalStar.Rootless.r187CriticalKernel_weight_square,
`LocalStar.Rootless.r187CriticalShell_scaled,
`LocalStar.Rootless.c34_shell_sum_closed,
`LocalStar.Rootless.c34_weighted_threshold,
`LocalStar.Rootless.p3cr_green_block_mass_balance,
`LocalStar.Rootless.p3cr_adaptive_green_balance,
`LocalStar.Rootless.p3cs_green_coarse_orthogonal,
`LocalStar.Rootless.p3cv_green_root_information,
`LocalStar.Rootless.p3bf_kappa_energy_ratio,
`LocalStar.Rootless.p3bf_kappa_converges,
`LocalStar.Rootless.p3bf_kappa_independent,
`LocalStar.Rootless.p3bg_kappa_step,
`LocalStar.Rootless.p3bg_kappa_succ_lt,
`LocalStar.Rootless.p3cn_hurwitz_square_limit,
`LocalStar.Rootless.p3co_hurwitz_enclosure,
`LocalStar.Rootless.r249C_lambda_closed,
`LocalStar.Rootless.HaarSieve.path_angle_trace,
`LocalStar.Rootless.HaarSieve.angleRatio_eq,
`LocalStar.Rootless.HaarSieve.angleProduct_eq,
`LocalStar.Rootless.HaarSieve.angleProduct_bound,
`bridge_A_to_E,
`CNNA.PaperFNativeBinary.binary_lambda,
`CNNA.PaperFNativeBinary.phase_power,
`CNNA.PaperFNativeBinary.phase_actual_read,
`CNNA.PaperFNativeBinary.parallel_exactly_one,
`CNNA.PaperFNativeBinary.each_tick,
`CNNA.PaperFNativeBinary.total_counts,
`C102.remove_unique,
`C102.actual_orthogonal,
`C102.actual_energy_split,
`LocalStar.Rootless.c108_actual_gram_diag,
`LocalStar.Rootless.c108_actual_gram_off,
`LocalStar.Rootless.c99_carrier_residual,
`LocalStar.Rootless.c99_proper_carrier_kernel,
`LocalStar.Rootless.c99_carrier_full_any_order,
`LocalStar.Rootless.c103_full_resolution,
`LocalStar.Rootless.c103_actual_cut_effects,
`LocalStar.Rootless.c103_deficit,
`LocalStar.Rootless.c103_weight_nonneg,
`LocalStar.Rootless.c103_weight_sum,
`LocalStar.Rootless.c105_no_actual_singleton,
`LocalStar.Rootless.c105_actual_positive_budget_obstruction,
`LocalStar.Rootless.c109_feeder_register_energies,
`LocalStar.Rootless.c109_feeder_register_complete,
`LocalStar.Rootless.c109_axis_fed_records_both_lit,
`LocalStar.cnnaDynamicPivotDefect,
`LocalStar.Rootless.HaarSieve.sieveFactor_mul_normalizedTrace,
`LocalStar.Rootless.HaarSieve.sieveProduct_mul_traceProduct,
`LocalStar.Rootless.HaarSieve.traceProduct_relative_error_with_cutoff,
`LocalStar.Rootless.HaarSieve.dvdN_iff_quotN_mul_eq,
`LocalStar.Rootless.HaarSieve.isPrime_eq_true_iff_no_proper_divisor,
`LocalStar.Rootless.HaarSieve.primeSieveProduct_step,
`LocalStar.Rootless.HaarSieve.primeTraceProduct_relative_defect,
`LocalStar.Rootless.HaarSieve.primeTraceProduct_relative_error_with_cutoff,
`LocalStar.Rootless.HaarSieve.primeTraceProduct_uniform_precision,
`LocalStar.Rootless.HaarSieve.floorQ_spec,
`LocalStar.Rootless.HaarSieve.sieveAdmits_spec,
`LocalStar.Rootless.HaarSieve.intervalRemainder_one_bounds,
`LocalStar.Rootless.HaarSieve.survivorCount_step,
`LocalStar.Rootless.HaarSieve.intervalRemainder_step,
`LocalStar.Rootless.HaarSieve.intervalRemainder_step_of_not_prime,
`LocalStar.Rootless.HaarSieve.intervalRemainder_haar_bound,
`LocalStar.Rootless.g_word_partition_threshold,
`LocalStar.Rootless.g_word_normalized_iff,
`LocalStar.Rootless.g_word_two_step,
`LocalStar.Rootless.g_word_critical_exact,
`LocalStar.Rootless.omegaRealSectorCross_cover_converges,
`LocalStar.Rootless.omegaRealSectorDirichlet_exact,
`LocalStar.Rootless.omegaRealSectorDirichlet_unique,
`LocalStar.Rootless.omegaHaarRealLift_globalSameTrace_lower,
`LocalStar.Rootless.omegaHaarRealLift_globalSameTrace_unique,
`LocalStar.Rootless.omegaHaarRealLift_constructionParameters_independent,
`LocalStar.Rootless.omegaHaarRealTrace_formDomain_hasUniqueMinimum,
`LocalStar.Rootless.omegaHaarRealLift_crossSector_trace_lower,
`LocalStar.Rootless.omegaHaarRealLift_crossSector_mutualTrace_iff]
run_cmd do
  let env ← getEnv
  for n in ns do
    match env.find? n with
    | none => logInfo m!"MISSING {n}"
    | some c =>
      let ax ← liftCoreM (collectAxioms n)
      let k := match c with | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM" | .inductInfo _ => "inductive" | _ => "other"
      IO.println s!"{n} | {k} | {(ax.map toString).qsort (· < ·)}"
