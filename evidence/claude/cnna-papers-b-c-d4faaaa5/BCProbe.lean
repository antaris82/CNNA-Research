import Lean
import ConsolidatedR53.PinnedCompletionExactStrength
import ConsolidatedR65.ChoiceTailEnergy
import ConsolidatedR67.HaarCompletenessSandwich
import ConsolidatedR70.EdgeUniqueChoice
import DimensionFoundation.BoundaryLongitudinal
import Finite_Sign.S1BirthWedge
import Finite_Sign.S2BirthOperator
import Finite_Sign.S4aElementaryBirths
import Finite_Sign.S4bBirthSpan
import Finite_Sign.S5BirthLieClosure
import LocalStar.BarycentricChoiceRetract
import LocalStar.BarycentricCompletionProperness
import LocalStar.BarycentricFlowCauchy
import LocalStar.BarycentricLocalObstructions
import LocalStar.BarycentricMetric
import LocalStar.BarycentricTrackedFlowData
import LocalStar.HistLieImage
import LocalStar.HistTransverse
import LocalStar.ResponseFullLieClassification
import LocalStar.ResponseFullLieTransport
import LocalStar.ResponseGenesisActualBirthTriplet
import LocalStar.ResponseGenesisLongitudinalBirthCommutator
import LocalStar.ResponseGenesisLongitudinalLieGeneration
import LocalStar.ResponseGenesisLongitudinalSixIndependenceDerived
import LocalStar.ResponseGenesisLongitudinalSixSpanning
import LocalStar.ResponsePLieClassification
import LocalStar.ResponsePLieGeneral
import Phase3_0008.PairSpace
import Phase3_0011.MatrixUnits
import Phase3_0011.ResponseExpressions
import Phase3_0013.OrderedPair
import Phase3_0024.SignCompleteness
import Phase3_0044.ProjectiveDistance
import Phase3_0045.ProjectiveOrientation
import Phase3_0047.ResponseGeometryBridge
import Phase3_0058.AmbientShift
import Phase3_0060.OmegaDefectBridge
import Phase3_0062.LineHolonomy
import Phase3_0063.GeneratedTriangle
import Phase3_0089.AmbientSectorProjection
import Phase3_0090.ErrorDecomposition
import Phase3_0091.AmbientSimplification
import Phase3_0099.RankFamilyBridge
import Phase3_0100.GlobalCommutant
import Phase3_0102.AngleContinuant
import Phase3_0102.FixedArityDynamics
import Phase3_0103.BinaryBlockReadout
import Phase3_0104.BinaryAtoms
import Phase3_0105.Trace
import Phase3_0107.RotationSupport
import Phase3_0117.FiniteResponseWordSpan
import Phase3_0125.MarkedChart
import Phase3_0125.QuaternionFixture
import Phase3_0126.SpinChartTransport
import Phase3_0126.SpinFaithfulness
import Phase3_0126.SpinWanderBridge
import Phase3_0137.ZornQuaternion
import Phase3_0152.PrimitiveSeedTotality
import Phase3_0152.StrongPrimitiveSeed
import Phase3_0164.GenesisCrossBargmann
import Phase3_0182.GenesisCofinalComplements
import Phase3_0198.GenesisDRPRecordLogic
import Phase3_0201.FoilR249SiblingRotations
import Phase3_0208.ExhaustionMetastability
import Phase3_0209.PairLLPO
import Phase3_0212.CL101Spectral
import Phase3_0212.CL106Phase
import Phase3_0212.CL57Native
import Phase3_0212.NativeActualCarrier
import Phase3_0212.NativeCompositionObstruction
import Phase3_0212.NativeFourObstruction
import Phase3_0212.NativeSixObstruction
import Phase3_0212.PaddingDefect
import Phase3_0222.CL220RegionalLogic
import Phase3_0222.CL220RegionalPredictionLimit
import Phase3_0244.CL205HArmBoost
import Phase3_0251.CR270e0dabNullScreen
import Phase3_0255.CR20b40093BlindCircular
import Phase3_0255.CR20b40093RealAnalyzer
import Phase3_0261.CL288FirstEventTreeN
import Phase3_0261.CL288OmegaTerminalDecision
import Phase3_0269.QuietDecisionLogic
import Phase3_0270.ReducedDecision
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport
import Rootless_Global.G0j56EdgeGradientFamilyClosure
import Rootless_Global.G222CofinalFirstHitEncoding
import Rootless_Global.G311FirstHitCertificateEquivalence
import Rootless_Global.G312FirstHitSupremum
import Rootless_Global.G411NamedEdgeLifting
import Rootless_Global.G417ExplicitNestedEdgeLift
import Rootless_Global.G460HaarGraphClosedness
import Rootless_Global.G461HaarFormOperatorRepresentation
import Rootless_Global.G462HaarProjectedOperatorBudget
import Rootless_Global.G465StrictHaarOperatorDomain
import Rootless_Global.G577HistoricalMixedReflection
import Rootless_Global.G579HistoricalCliffordRelations
import Rootless_Global.G614MarkedShellConformalTransport
import Rootless_Global.G636HaarBasedMarkingHolonomy
import Rootless_Global.G638HaarMarkingOrientation
import Rootless_Global.G641HaarAdjacentAmbientRotations
import Rootless_Global.G643HaarRotationFrameCovariance
import Rootless_Global.G644HaarBivectorCoordinateBridge
import Rootless_Global.G645HaarSimpleRotationBivectors
import Rootless_Global.G647HaarQuaternionLieBridge
import Rootless_Global.G650HaarLieAngleClassification
import Rootless_Global.G652HaarMarkedLieClassification
import Rootless_Global.G654HaarTwistedSkewComparison
import Rootless_Global.G656HaarMarkedHolonomyFrame
import Rootless_Global.G657HaarHolonomyLieOperatorConnection
import Rootless_Global.G677HaarCliffordFormPencil
import Rootless_Global.G708HaarAlgebraComplexClassification
import Rootless_Global.G730HaarWordRotationObstruction
import Rootless_Global.G731HaarRotationIntertwining
import Rootless_Global.G744HaarCompletionRangePrinciples
import Rootless_Global.G745HaarTailStrength
import Rootless_Global.G746BoundedEnergyTailTightLPO
import Rootless_Global.G751LPOUniqueBinaryChoice
import Rootless_Global.G753RestrictedComparisonsAndEnergyModuli
import Rootless_Global.G754DecidedChoiceExactStrength
import Rootless_Global.G759TailCounterprecision
import Rootless_Global.G760SigmaOneComprehension
import Rootless_Global.G763MinimalRealTailContracts
import Rootless_Global.G764FiniteArithFormula
import Rootless_Global.G766CompModulusDischarge
import Rootless_Global.G770ConformalTransportLieGeneration
import Rootless_Global.G774LockBasisConsolidation
import TreeAnalysis.ApartnessStrength
import TreeAnalysis.CompletenessScope
import TreeAnalysis.LiftingPrinciples
import TreeAnalysis.RayDecisionPrinciples
import TreeAnalysis.SupremumScope
open Lean Elab Command
def ns : List Name := [`LocalStar.Rootless.omegaFirstHit_certificate_iff_decision,
`LocalStar.Rootless.omegaFirstHit_finiteGradient_iff_decision,
`LocalStar.Rootless.omegaFirstHit_SupData_iff_decision,
`LocalStar.Rootless.c101_tie_iff,
`LocalStar.Rootless.c101_gap_eq,
`LocalStar.Rootless.c101_positive_iff,
`LocalStar.Rootless.c101_zero_iff,
`LocalStar.Rootless.RegionalLogic.strong_iff_split,
`LocalStar.Rootless.RegionalLogic.tight_realization_iff_strong,
`RayDecision.ray_eq_or_ne_iff_wlpo,
`RayDecision.ray_ne_diff_iff_markov,
`RayDecision.ray_eq_or_diff_iff_lpo,
`TreeR.apart_of_gap,
`TreeR.eq_zero_of_no_gap,
`TreeR.zeroOrApart_iff_lpo,
`TreeR.neImpliesApart_iff_markov,
`TreeR.inv_iff_markov,
`LocalStar.Rootless.c101_first_hit_value,
`LocalStar.Rootless.c101_markov_unit,
`LocalStar.Rootless.c101_gap_lpo,
`LocalStar.Rootless.c101_gap_wlpo,
`LocalStar.Rootless.c101_no_hit_tail_upper,
`LocalStar.Rootless.c101_cert_at,
`LocalStar.Rootless.c101_cert_bound,
`LocalStar.Rootless.c101_delayed_positive,
`LocalStar.Rootless.c101_no_finite_prefix_gap,
`LocalStar.Rootless.omegaFirstHitData,
`LocalStar.Rootless.omegaFirstHitData_of_silent,
`LocalStar.Rootless.omegaFirstHitData_eq_cut,
`LocalStar.Rootless.omegaFirstHitData_energyBound,
`LocalStar.Rootless.omegaFiniteGradient_hasCertifiedCut,
`TreeR.predicateTwoPoint_lub_iff,
`TreeR.predicateTwoPoint_data_iff,
`TreeR.SupData.isLUB,
`TreeR.SupData.sup_approx,
`TreeR.SupData.sup_least,
`TreeR.wlpo_of_unrestrictedLUB,
`TreeR.cl43_product_zero_iff_not_both_positive,
`TreeR.cl43_pair_llpo_zero_product,
`TreeR.cl43_calibrated_zero_disjunction,
`LocalStar.Rootless.r29UniqueBinaryChoice_of_choiceNN,
`LocalStar.Rootless.r32DecidedChoice_iff_uniqueBinary,
`LocalStar.Rootless.r29SequenceLifting_of_lpo_uniqueBinary,
`LocalStar.Rootless.r35PositiveTrace_iff_sigmaOne_lifting,
`LocalStar.Rootless.r35ComparisonChoice_iff_sigmaOne_lifting,
`LocalStar.Rootless.r46LPO_UBC_iff_sigmaOne_decPres,
`LocalStar.Rootless.r36ArithFormula_comprehension,
`LocalStar.Rootless.r36ArithFormula_outerWitnessChoice,
`TreeR.tower_limit,
`TreeR.complete_of_lifting,
`TreeR.complete_iff_cauchyApprox,
`LocalStar.Rootless.r37CompConverges_named,
`LocalStar.Rootless.r37CompComplete_iff_modFree_of_lpo_uniqueBinary,
`LocalStar.Rootless.omegaPinnedRealEnergyCauchy_strongExists_iff_gradientExists,
`LocalStar.Rootless.r53_global_pinned_complete_iff_scalar_and_assembly,
`LocalStar.Rootless.r69C_globalAssembly_of_uniqueChoice,
`LocalStar.Rootless.r69C_globalPinned_iff_scalar_of_uniqueChoice,
`LocalStar.Rootless.r67C_haarClassComplete_sandwich,
`LocalStar.Rootless.omegaRationalEdgeIntegral_on,
`LocalStar.Rootless.omegaRationalEdgeIntegral_outside,
`LocalStar.Rootless.omegaRationalEdgeIntegral_bounded,
`LocalStar.Rootless.omegaFiniteEdgeIntegral_error_bound,
`LocalStar.Rootless.omegaNamedNestedData_tracked_lift,
`LocalStar.Rootless.omegaNestedRationalEdgeCode_lift,
`LocalStar.Rootless.r26HaarRepresentable_iff_names_sup,
`LocalStar.Rootless.r26HaarRepresentable_iff_names_locatedTail,
`LocalStar.Rootless.r26HaarRepresentable_iff_tail_of_choice_lifting,
`LocalStar.Rootless.r26EdgeNaming_iff_sequenceLifting,
`LocalStar.Rootless.r27TailTight_iff_exhaustion_near,
`LocalStar.Rootless.r27RationalTailTight_iff_LPO,
`LocalStar.Rootless.r27RealTailTight_iff_LPO_of_lifting,
`LocalStar.Rootless.r29RealTailTight_iff_LPO_of_uniqueBinary,
`LocalStar.Rootless.r36TailTight_of_perPrecision_lpo,
`LocalStar.Rootless.r36TailTight_of_edgeNames_lpo,
`LocalStar.Rootless.r36TailTight_of_namedEnergies_lpo,
`LocalStar.Rootless.r31TailCutModulus_of_lpo_uniqueBinary,
`LocalStar.Rootless.cl42_bounded_energy_no_counterprecision,
`LocalStar.Rootless.cl42_energy_window_with_budget,
`LocalStar.Rootless.cl42_energy_window_integer_budget,
`LocalStar.Rootless.cl42_bounded_energy_has_window,
`LocalStar.Rootless.r34Counterprecision_not_tailTight,
`LocalStar.Rootless.r34Counterprecision_of_not_tailTight,
`LocalStar.Rootless.r65_tailTight_energyLimit_of_choice,
`LocalStar.Rootless.r65_energyLimit_iff_tailTight_of_choice,
`LocalStar.Rootless.r65_energyLimit_addClosed_of_choice,
`LocalStar.Rootless.r65_energyLimit_crossConvergent_of_choice,
`LocalStar.Rootless.omegaHaarTrackedGraph_domain_dense,
`LocalStar.Rootless.omegaHaarTrackedGraph_closed_relative,
`LocalStar.Rootless.omegaHaarTrackedGraph_iff_form_pair,
`LocalStar.Rootless.omegaHaarTrackedResolvent_form_equation,
`LocalStar.Rootless.omegaHaarFormEquation_unique,
`LocalStar.Rootless.omegaHaarTrackedGraph_uniform_cut_budget,
`LocalStar.Rootless.omegaBinaryHaarSeriesOperator_norm,
`LocalStar.Rootless.omegaBinaryHaarFormWitness_domain,
`LocalStar.Rootless.omegaBinaryHaarFormWitness_not_operator,
`LocalStar.Rootless.omegaBinaryHaarOperatorDomain_strict,
`ChildModule.PaddingDefect.defect_square,
`ChildModule.PaddingDefect.defect_square_uniform,
`ChildModule.PaddingDefect.defect_square_bound,
`ChildModule.PaddingDefect.commutes_iff_sum_zero,
`Longitudinal.padSucc_u_not_inL,
`Longitudinal.no_finSupp_uniform_limit,
`LocalStar.SComplex.advSec_spec,
`LocalStar.SComplex.adv_trackedFlowData,
`LocalStar.SComplex.adv_toPoint_surjective,
`LocalStar.SComplex.adv_baryChoice_iff_choiceNN,
`LocalStar.SComplex.realFlow_image_iff_tail_of_choiceNN,
`LocalStar.SComplex.trunc_converges,
`LocalStar.SComplex.trackedApproxQ_isometric_bijection,
`LocalStar.SComplex.rayFlow_not_point,
`LocalStar.SComplex.embed_surjective_classification,
`LocalStar.SComplex.infPoint_no_finite_real,
`LocalStar.SComplex.separated_family_in_ball,
`LocalStar.SComplex.not_locallyCompact_completion,
`LocalStar.SComplex.no_chart_completion,
`LocalStar.SComplex.weakE_strictly_finer,
`LocalStar.SComplex.completion_trace_ne_weak,
`LocalStar.SComplex.local_unbounded_dim_chain,
`LocalStar.Rootless.RegionalLogic.initial_dark,
`LocalStar.Rootless.RegionalLogic.finite_energy,
`LocalStar.Rootless.RegionalLogic.sample_pulse,
`LocalStar.Rootless.RegionalLogic.compatible,
`LocalStar.Rootless.RegionalLogic.quiet_iff,
`LocalStar.Rootless.RegionalLogic.hit_iff,
`LocalStar.Rootless.RegionalLogic.decide_iff_wlpo,
`LocalStar.Rootless.RegionalLogic.witness_iff_markov,
`LocalStar.Rootless.RegionalLogic.resolve_iff_lpo,
`LocalStar.Rootless.RegionalLogic.strong_iff_lpo,
`LocalStar.Rootless.RegionalPredictionLimit.all_tight_iff_lpo,
`LocalStar.Rootless.RegionalPredictionLimit.signed_divergence,
`LocalStar.Rootless.RegionalPredictionLimit.optimal_bound_iff,
`LocalStar.Rootless.ff_cofinal_no_uniform_finite_prefix,
`LocalStar.Rootless.ff_cofinal_visible_modulus,
`LocalStar.Rootless.ff_cofinal_data_injective,
`LocalStar.Rootless.ff_logic_record_formula,
`LocalStar.Rootless.ff_logic_gain_positive,
`LocalStar.Rootless.ff_logic_record_zero_iff,
`LocalStar.Rootless.ff_logic_record_positive_iff,
`LocalStar.Rootless.ff_logic_record_wlpo,
`LocalStar.Rootless.ff_logic_record_markov,
`LocalStar.Rootless.ff_logic_record_lpo,
`LocalStar.Rootless.ff_logic_record_no_finite_dark_certificate,
`CNNA.FirstEventTreeN.locked_iff_robust,
`CNNA.FirstEventTreeN.locked_iff_majority,
`CNNA.OmegaTerminalDecision.half_majority,
`CNNA.OmegaTerminalDecision.derived_terminal_gap,
`CNNA.OmegaTerminalDecision.cubic_terminal_decision,
`CNNA.OmegaTerminalDecision.nonzero_balanced_no_lock,
`CNNA.QuietDecisionLogic.fires_iff_gap,
`CNNA.QuietDecisionLogic.tied_iff_zero,
`CNNA.QuietDecisionLogic.classify_iff_lpo,
`CNNA.QuietDecisionLogic.decide_fire_iff_lpo,
`CNNA.QuietDecisionLogic.nontie_to_fire_iff_markov,
`CNNA.ReducedDecision.stable_reduced_majority,
`LocalStar.FullLie.lieGen_respFam_iff,
`LocalStar.FullLie.lieGen_singFam_iff,
`LocalStar.FullLie.coord_bijection,
`LocalStar.FullLie.comp_opMul_star,
`LocalStar.FullLie.gram_gInv,
`LocalStar.FullLie.gInv_gram,
`LocalStar.FullLie.PhiZ_mul,
`LocalStar.FullLie.gl_iso,
`LocalStar.FullLie.uDZ_mul,
`LocalStar.FullLie.mul_uDZ,
`LocalStar.FullLie.comp_uDZ,
`LocalStar.FullLie.uDZ_ne_id,
`LocalStar.FullLie.comp_not_hom,
`LocalStar.FullLie.dimension_sixteen,
`LocalStar.PLieG.compressG_comm_rank_two,
`LocalStar.PLieG.compressG_kernel_not_ideal,
`LocalStar.PLieG.lieGen_PFamG_iff,
`LocalStar.PLieG.lieGen_PFamG_gl,
`LocalStar.PLie.compressFullToP_not_lie_singletons,
`LocalStar.PLie.dimension_nine,
`LocalStar.birth_comm_child,
`LocalStar.birth_gram_det,
`LocalStar.birthOp_cube,
`LocalStar.pairBirthOp_entry,
`LocalStar.skewReconstruct_eq,
`LocalStar.pairBirthSpan_iff_skew,
`LocalStar.pairBirthSpan_starComm,
`LocalStar.birthLieGen_iff_skew,
`LocalStar.PLie.b23ae_actual_triplet_general,
`LocalStar.PLie.b23ah_longitudinal_comm_entry,
`LocalStar.PLie.b23aj13_six_independent,
`LocalStar.PLie.b23aj19_six_spanning,
`LocalStar.PLie.b23aj19_eq_of_six_measurements,
`LocalStar.PLie.b23aj20_lieGen_iff_skewGauge,
`LocalStar.Rootless.r160StageReflection_square,
`LocalStar.Rootless.r160Stage_comm_reflection_anticomm,
`LocalStar.Rootless.r160StagePQ_nilpotent,
`LocalStar.Rootless.r160StageQP_nilpotent,
`LocalStar.Rootless.r160Stage_cross_square,
`LocalStar.Rootless.r160Local_mixed_lorentz_not_longLie,
`LocalStar.HistLie.histT_eq_adQ,
`LocalStar.HistLie.histT_eq_zero_iff,
`LocalStar.HistLie.hist_basis,
`LocalStar.HistLie.histSpan_iff,
`LocalStar.HistLie.histT_bracket_quat,
`LocalStar.HistLie.histT_unscaled_ne,
`LocalStar.HistLie.histDer_injective,
`LocalStar.HistLie.histDer_bracket,
`LocalStar.HistLie.histImage_not_ideal,
`LocalStar.Zorn.p3ep_embed_mul,
`LocalStar.Zorn.p3ep_embed_injective,
`LocalStar.Zorn.p3ep_embed_norm,
`LocalStar.Zorn.p3ep_double_mul,
`LocalStar.Zorn.p3ep_double_norm,
`LocalStar.Zorn.p3ep_double_undouble,
`LocalStar.Zorn.p3ep_undouble_double,
`LocalStar.Zorn.p3ep_undouble_mul,
`LocalStar.Zorn.p3ep_undouble_norm,
`LocalStar.CNNA27.actual_native_norm,
`LocalStar.CNNA27.actual_four_native_no_composition,
`LocalStar.CNNA27.actual_eight_native_no_composition,
`LocalStar.CNNA27.native_transport_composition,
`LocalStar.CNNA27.native_four_diagonal_no_composition,
`LocalStar.CNNA27.native_eight_diagonal_no_composition,
`LocalStar.Rootless.r252_J_cube,
`LocalStar.Rootless.r252_J_square,
`LocalStar.Rootless.r252_plane_injective,
`LocalStar.Rootless.r252_C_image,
`LocalStar.Rootless.r252_cross_rank_at,
`LocalStar.Rootless.cnnaTrace_commutator_support,
`LocalStar.Rootless.cl21_actual_finite_span,
`LocalStar.Rootless.cl21_perp_commute,
`LocalStar.Rootless.cl21_ordered_invariant,
`LocalStar.Rootless.p3cm_ambient_variation_idem,
`LocalStar.Rootless.p3cm_ambient_variation_selfAdjoint,
`LocalStar.Rootless.p3cm_ambient_variation_best,
`LocalStar.Rootless.p3cm_ambient_named_modulus,
`LocalStar.Rootless.p3cm_ambient_adjacent_noncommuting,
`LocalStar.Rootless.p3cn_total_error_split,
`LocalStar.Rootless.p3co_ambient_decomposition,
`LocalStar.Rootless.p3co_ambient_pairwise_orthogonal,
`LocalStar.Rootless.r188Commutator_rebase,
`LocalStar.Rootless.r188Complex_rebase,
`LocalStar.Rootless.r188TipWitness_history_order_lost,
`LocalStar.Rootless.r188TipComplex_no_intertwiner,
`LocalStar.Rootless.p3h_pair_J_square,
`LocalStar.Rootless.p3h_pair_J_skew,
`LocalStar.Rootless.p3h_pair_J_isometry,
`LocalStar.Rootless.p3k_response_expr_J_strong,
`LocalStar.Rootless.p3k_diag_error_lower,
`LocalStar.Rootless.p3m_ordered_J_unique,
`LocalStar.Rootless.p3m_reverse_not_ordered,
`LocalStar.Rootless.p3x_cofinal_classification_exists,
`LocalStar.Rootless.p3au_fixed_data_iff,
`LocalStar.Rootless.p3at_line_distance_square,
`LocalStar.Rootless.p3aw_projective_transport_of_intertwining,
`LocalStar.Rootless.p3cx_global_real_commutant_scalar,
`LocalStar.Rootless.r185Algebra_no_global_complex,
`LocalStar.Rootless.r185Expr_square_gap,
`LocalStar.Rootless.r173Holonomy_pair,
`LocalStar.Rootless.r173Holonomy_comp,
`LocalStar.Rootless.r173Holonomy_inverse,
`LocalStar.Rootless.r173Holonomy_orientation,
`LocalStar.Rootless.r173MarkedRectangle_holonomy_exists,
`LocalStar.Rootless.r176Marked_holonomy_rotation,
`LocalStar.Rootless.r174AmbientRotation_samePlane_comm,
`LocalStar.Rootless.r174MarkedAdjacent_ambient_noncommute,
`LocalStar.Rootless.r176Simple_square,
`LocalStar.Rootless.r176AmbientRotation_polynomial,
`LocalStar.Rootless.r168MarkedWeight_real,
`LocalStar.Rootless.r168Marked_conformalGain_iff,
`LocalStar.Rootless.r175BivAction_bracket,
`LocalStar.Rootless.r175BivAction_faithful,
`LocalStar.Rootless.r175Centralizer_iff,
`LocalStar.Rootless.r175Marked_fourFrame_nonunary,
`LocalStar.Rootless.r176Marked_generated_classification,
`LocalStar.Rootless.r41MarkedConformal_iff_u2Generation,
`LocalStar.Rootless.r179Marked_clifford_form,
`LocalStar.Rootless.r179CliffordDet,
`LocalStar.Rootless.r176TwistedSkew_iff_commute,
`LocalStar.Rootless.r176TwistedSimple_not_skew,
`LocalStar.Rootless.p3ea_chart_signed_pair,
`LocalStar.Rootless.p3ea_increment_signed_pair,
`ResponseSpinFixture.aLift_sq,
`ResponseSpinFixture.all_lift_commutators,
`ResponseSpinFixture.mul_visible,
`ResponseSpinFixture.no_unit_preserving_lift,
`LocalStar.Rootless.p3ed_actual_action_kernel,
`LocalStar.Rootless.p3ed_left_distinguishes_center,
`LocalStar.Rootless.p3ed_response_all_lifts,
`LocalStar.Rootless.p3ed_moving_chart_identity,
`LocalStar.Rootless.p3ed_transport_coordinates,
`LocalStar.Rootless.p3bl_bargmann_cyclic,
`LocalStar.Rootless.p3bl_bargmann_phase,
`LocalStar.Rootless.p3bl_bargmann_norm,
`LocalStar.Rootless.p3bl_line_loop_read,
`LocalStar.Rootless.p3bl_line_loop_energy,
`LocalStar.Rootless.cl38_generated_triangle_units,
`LocalStar.Rootless.cl38_generated_triangle_bargmann,
`LocalStar.Rootless.cl38_generated_triangle_phase,
`LocalStar.Rootless.cl38_generated_triangle_energy,
`LocalStar.Rootless.cl38_triangle_phase_unique,
`LocalStar.Rootless.c106_actual_read,
`LocalStar.Rootless.c106_actual_common,
`LocalStar.Rootless.c106_cross_norm,
`CL57.word_preserves_pair,
`CL57.root_cross,
`CNNA.NullScreen.perp,
`CNNA.NullScreen.point_read,
`CNNA.NullScreen.read_point,
`CNNA.NullScreen.pair_point,
`CNNA.NullScreen.all_null_linear,
`CNNA.NullScreen.quarter_point,
`CNNA.NullScreen.no_fixed_polarization,
`CNNA.NullScreen.boost_ray,
`CNNA.NullScreen.boost_point,
`LocalStar.Rootless.h_arm_boost_clock,
`LocalStar.Rootless.h_arm_boost_not_invariant,
`CNNA.BlindCircular.distinguishes,
`CNNA.BlindCircular.twin_sources,
`CNNA.RealAnalyzer.resolved,
`CNNA.RealAnalyzer.real_handed,
`LocalStar.Rootless.p3bh_ambient_shift_pair,
`LocalStar.Rootless.p3bh_ambient_back_shift,
`LocalStar.Rootless.p3bh_ambient_shift_not_surjective,
`LocalStar.Rootless.p3bj_omega_shift_defect_twice,
`LocalStar.Rootless.p3bj_omega_shift_defect_orthogonal_twice,
`LocalStar.Rootless.p3cz_binary_region_algebra_commute,
`LocalStar.Rootless.p3da_binary_modes_total,
`LocalStar.Rootless.cnna_binary_shells_exhaust,
`LocalStar.Rootless.ff_r249_ternary_quaternary_two_independent_channels,
`LocalStar.Rootless.ff_r249_ternary_quaternary_shared_rotation,
`LocalStar.Rootless.p3cz_rotation_imag_continuant,
`LocalStar.Rootless.p3ss_root_mirror,
`LocalStar.Rootless.p3ss_seed_overlap_cases,
`LocalStar.Rootless.p3st_primitive_seed_total,
`LocalStar.Rootless.p3ss_ternary_root_weight,
`LocalStar.Rootless.p3cw_eta_root_pair,
`LocalStar.Rootless.p3cw_eta_rank_normalized,
`LocalStar.Rootless.p3cw_eta_rank_actual,
`LocalStar.Rootless.ff_cross_eta_distinct_pair,
`LocalStar.Rootless.ff_cross_eta_triangle,
`LocalStar.Rootless.p3de_complement_square]
run_cmd do
  let env ← getEnv
  for n in ns do
    match env.find? n with
    | none => logInfo m!"MISSING {n}"
    | some c =>
      let ax ← liftCoreM (collectAxioms n)
      let k := match c with | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM" | .inductInfo _ => "inductive" | _ => "other"
      IO.println s!"{n} | {k} | {(ax.map toString).qsort (· < ·)}"
