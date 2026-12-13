import LocalStar
import LocalStar.ResponseGenesisActualBirthTriplet
import LocalStar.ResponseGenesisActualCliffordCoordinates
import LocalStar.ResponseGenesisActualFrameRead
import LocalStar.ResponseGenesisActualLieRotations
import LocalStar.ResponseGenesisActualOuterAction
import LocalStar.ResponseGenesisBirthHistoryStages
import LocalStar.ResponseGenesisBirthInnovationBridge
import LocalStar.ResponseGenesisBirthInnovationHistorical
import LocalStar.ResponseGenesisBirthInnovationProjection
import LocalStar.ResponseGenesisBirthInnovationTriple
import LocalStar.ResponseGenesisCanonicalBirthLieNormalForm
import LocalStar.ResponseGenesisEffectiveBirthStages
import LocalStar.ResponseGenesisEffectiveBirthUpdate
import LocalStar.ResponseGenesisEffectiveUpdateReduction
import LocalStar.ResponseGenesisFivepointCanonicalSix
import LocalStar.ResponseGenesisFivepointFrameBracket
import LocalStar.ResponseGenesisFivepointFrameFaithfulness
import LocalStar.ResponseGenesisFivepointFrameLinearSpan
import LocalStar.ResponseGenesisFivepointFrameTransport
import LocalStar.ResponseGenesisFivepointLieCharacterization
import LocalStar.ResponseGenesisFivepointSixAction
import LocalStar.ResponseGenesisFivepointSixSurjectivity
import LocalStar.ResponseGenesisHistoryTransport
import LocalStar.ResponseGenesisLastBirthExplicitSix
import LocalStar.ResponseGenesisLieBasisReconstruction
import LocalStar.ResponseGenesisLieBivectorAlgebra
import LocalStar.ResponseGenesisLieCoefficientUniqueness
import LocalStar.ResponseGenesisLieFrame
import LocalStar.ResponseGenesisLongitudinalBirthCommutator
import LocalStar.ResponseGenesisLongitudinalBirthIndependence
import LocalStar.ResponseGenesisLongitudinalBirthNonzero
import LocalStar.ResponseGenesisLongitudinalBracketSupport
import LocalStar.ResponseGenesisLongitudinalCenterKernel
import LocalStar.ResponseGenesisLongitudinalCenterSurjectivity
import LocalStar.ResponseGenesisLongitudinalLieGeneration
import LocalStar.ResponseGenesisLongitudinalNormalization
import LocalStar.ResponseGenesisLongitudinalPivotDifference
import LocalStar.ResponseGenesisLongitudinalPivotFactorization
import LocalStar.ResponseGenesisLongitudinalRemainingFactors
import LocalStar.ResponseGenesisLongitudinalResidualOperatorKernel
import LocalStar.ResponseGenesisLongitudinalResidualScalarKernel
import LocalStar.ResponseGenesisLongitudinalSixCarrier
import LocalStar.ResponseGenesisLongitudinalSixCoordinates
import LocalStar.ResponseGenesisLongitudinalSixIndependenceDerived
import LocalStar.ResponseGenesisLongitudinalSixSpanning
import LocalStar.ResponseGenesisLongitudinalStageCoordinates
import LocalStar.ResponseGenesisLongitudinalStageGram
import LocalStar.ResponseGenesisLongitudinalTriangularCriterion
import LocalStar.ResponseGenesisLongitudinalTriangularFirst
import LocalStar.ResponseGenesisLongitudinalTriangularSurjectivity
import LocalStar.ResponseGenesisLongitudinalWedgeKernel
import LocalStar.ResponseGenesisLongitudinalWedgeProducts
import LocalStar.ResponseGenesisLorentzBivector
import LocalStar.ResponseGenesisLorentzCliffordVolume
import LocalStar.ResponseGenesisProjectedFramePair
import LocalStar.ResponseGenesisShellLorentzBridge
import LocalStar.ResponseGenesisStageLongitudinalIdempotence
import LocalStar.ResponseGenesisStageProjectorInterface
import LocalStar.ResponseGenesisStageProjectorMixedEquality
import LocalStar.ResponseGenesisStageProjectorMixedVector
import LocalStar.ResponseGenesisStageProjectorOrthogonality
import LocalStar.ResponseGenesisStageRelativeMixing
import LocalStar.ResponseGenesisStageRelativeTriple
import LocalStar.ResponseGenesisTransverseBirthIncrement
import LocalStar.ResponseGenesisZornSignComparison
import LocalStar.ResponseLorentzB13BasisNondegenerate
import LocalStar.ResponseLorentzB13Carrier
import LocalStar.ResponseLorentzB13Core
import LocalStar.ResponseLorentzB13GenesisBridge
import LocalStar.ResponseLorentzB13GenesisHistoryZorn
import LocalStar.ResponseLorentzB13GenesisLorentz
import LocalStar.ResponseLorentzB13GenesisNormalization
import LocalStar.ResponseLorentzB13GenesisNormalizationLimits
import LocalStar.ResponseLorentzB13GenesisWedge
import LocalStar.ResponseLorentzB13GramIndependence
import LocalStar.ResponseLorentzB13GramMatrix
import LocalStar.ResponseLorentzB13MetricCross
import LocalStar.ResponseLorentzB13MetricLongitudinal
import LocalStar.ResponseLorentzB13MetricPair
import LocalStar.ResponseLorentzB13OddExtraction
import LocalStar.ResponseLorentzB13OddProjection
import LocalStar.ResponseLorentzB13Parity
import LocalStar.ResponseLorentzB13PermutationPair
import LocalStar.ResponseLorentzB13PermutationPrelude
import LocalStar.ResponseLorentzB13SelectionNoUnique
import LocalStar.ResponseLorentzB13UnitFormRejection
import LocalStar.ResponseLorentzB13SignAmbiguity
import LocalStar.ResponseLorentzB13SpanPrelude
import LocalStar.ResponseLorentzB13SpanReconstruction
import LocalStar.ResponseLorentzB13SpectralCarrier
import LocalStar.ResponseLorentzB13TransverseCoordinates
import LocalStar.ResponseLorentzB13TransverseGram
import LocalStar.ResponseLorentzB13UnitObstruction
import LocalStar.ResponseLorentzB13ZeroSum
import LocalStar.ResponseLorentzDefect
import LocalStar.ResponseLorentzDiagonalCore
import LocalStar.ResponseLorentzDiagonalSymmetry
import LocalStar.ResponseLorentzFormCoordinates
import LocalStar.ResponseLorentzFormExistence
import LocalStar.ResponseLorentzFormSpec
import LocalStar.ResponseLorentzLeafEntries
import LocalStar.ResponseLorentzNormalization
import LocalStar.ResponseLorentzUniqueness
import LocalStarAudit.Command

/-!
# LocalStar audit entry point

`lake build LocalStarAudit.Run` (or `lake env lean LocalStarAudit/Run.lean`) runs the fail-closed
audit over every constant of every `LocalStar` module: kernel-axiom closure only `propext` /
`Quot.sound`, no axiom / unsafe / opaque / `implemented_by` declarations, no `Classical`
constants, no built-in number carriers in handwritten constants.  Any violation is an
elaboration error.  This file declares no constants of its own.
-/

#local_star_audit

#local_star_require
  LocalStar.embed_injective LocalStar.inStar_iff_embed LocalStar.starEdge_iff
  LocalStar.adjacent_overlap LocalStar.adjacent_edges_disjoint LocalStar.unique_owner
  LocalStar.net_current_zero LocalStar.lap_const LocalStar.lap_symm LocalStar.pair_lap_self
  LocalStar.energy_nonneg LocalStar.energy_eq_zero_iff LocalStar.grounded_energy_pos
  LocalStar.ungauged_not_definite
  LocalStar.groundedSolve_spec LocalStar.grounded_unique LocalStar.resistance_measured
  LocalStar.resistance_center_leaf LocalStar.resistance_leaf_leaf LocalStar.resistance_self
  LocalStar.gramRes_divisor_ne_zero LocalStar.gramRes_eq_delta LocalStar.gramRes_pos_def
  LocalStar.gramCoord_eq LocalStar.gram_comparison
  LocalStar.harmExt_spec LocalStar.harmExt_unique LocalStar.harmExt_energy_min
  LocalStar.dtnMat_eq_nf LocalStar.dtnMat_center_retained LocalStar.dtnMat_center_eliminated
  LocalStar.dtn_boundary_energy LocalStar.respR_outer LocalStar.respR_kernel LocalStar.respR_psd
  LocalStar.respR_grounded_pos LocalStar.respR_range LocalStar.respR_empty
  LocalStar.respP_kernel LocalStar.respP_psd LocalStar.respP_grounded_pos LocalStar.respP_range
  LocalStar.respP_offdiag LocalStar.respP_singleton
  LocalStar.schurLeaves_eq_respR LocalStar.pivotElim_respR LocalStar.stepwise_eq_direct
  LocalStar.resistance_preserved LocalStar.dtn_grounded_injective
  LocalStar.comm_skew LocalStar.commRR_nonzero_iff LocalStar.commPP_nonzero_iff
  LocalStar.commRP_nonzero_iff LocalStar.commPR_nonzero_iff LocalStar.nested_respP_commute
  LocalStar.nested_respR_noncommute
  LocalStar.dtnMat_zero_iff LocalStar.dtnMat_eq_iff LocalStar.configs_count
  LocalStar.singletons_count LocalStar.reps_cover LocalStar.reps_distinct LocalStar.reps_count
  LocalStar.critB_spec LocalStar.configs_count_four LocalStar.reps_count_four
  LocalStar.pairs_count_four LocalStar.census_nonzero_four LocalStar.census_zero_four
  LocalStar.uembed_injective LocalStar.inUnion_iff LocalStar.union_overlap
  LocalStar.incL_eq_incR_iff LocalStar.uedge_injective LocalStar.inUnionEdges_iff
  LocalStar.unionEdges_nodup LocalStar.mapL_uedge_ueEnum
  LocalStar.K1_eq_add LocalStar.K0_eq_Lleft LocalStar.Lright_incR LocalStar.Lright_outside
  LocalStar.kirchhoff_shared LocalStar.uact_K1_const
  LocalStar.pivot_eq LocalStar.pivot_ne_zero LocalStar.K2_eq_schur LocalStar.K2_row_shared
  LocalStar.K2_col_shared LocalStar.clique_conductance LocalStar.nbrs_uncoupled_before
  LocalStar.hext_harmonic LocalStar.hext_unique LocalStar.schur_response
  LocalStar.energy_preserved LocalStar.isolated_clique LocalStar.pivot_conductances_differ
  LocalStar.C10_skew LocalStar.C20_skew LocalStar.C12_skew LocalStar.C10_entry
  LocalStar.C20_entry LocalStar.C12_entry LocalStar.C12_zero_one LocalStar.C12_nonzero_iff
  LocalStar.growth_comm_one LocalStar.growth_comm_ge_two
  LocalStar.Tests.test_clique_b4 LocalStar.Tests.test_isolated_b4
  LocalStar.Tests.test_pivots_differ_b4 LocalStar.Tests.test_growth_b1
  LocalStar.Tests.test_growth_b2 LocalStar.Tests.test_growth_b4
  LocalStar.Wired.prefixAt_injective LocalStar.Wired.firstRay_prefix_ne
  LocalStar.Wired.firstRay_deep LocalStar.Wired.rootEdges_prefixAt_succ
  LocalStar.Wired.pathPot_exp LocalStar.Wired.path_resistance LocalStar.Wired.path_unique
  LocalStar.Wired.path_resistance_unbounded LocalStar.Wired.ray_series_unbounded
  LocalStar.Wired.wire_level LocalStar.Wired.vert_injective LocalStar.Wired.wire_root_ne_counter
  LocalStar.Wired.wedge_ambient_iff LocalStar.Wired.wedge_ambient_injective
  LocalStar.Wired.nodeExp_toWord LocalStar.Wired.nodeExp_ofWord
  LocalStar.Wired.wiredPot_exp LocalStar.Wired.branch_exp LocalStar.Wired.exp_root_unique
  LocalStar.Wired.exp_root LocalStar.Wired.exp_unique LocalStar.Wired.wiredR_measured
  LocalStar.Wired.nodeExp_exists LocalStar.Wired.nodeExp_unique LocalStar.Wired.nodeExp_measured
  LocalStar.Wired.branch_current LocalStar.Wired.wiredR_succ LocalStar.Wired.wiredR_zero
  LocalStar.Wired.wiredR_pos LocalStar.Wired.no_experiment_arity_zero
  LocalStar.Wired.wiredR_mul_bm1 LocalStar.Wired.wiredR_closed LocalStar.Wired.Rinf_sub_wiredR
  LocalStar.Wired.pw_binv_eq LocalStar.Wired.wiredR_one LocalStar.Wired.wiredR_one_unbounded
  LocalStar.Wired.wiredG_sub LocalStar.Wired.wiredG_tail_bounds
  LocalStar.Wired.hext_spec LocalStar.Wired.hext_unique LocalStar.Wired.dtnMat_eq
  LocalStar.Wired.dtn_apply LocalStar.Wired.dtnMat_symm LocalStar.Wired.dtnMat_row_zero
  LocalStar.Wired.dtn_quad LocalStar.Wired.dtn_psd LocalStar.Wired.dtn_kernel
  LocalStar.Wired.dtn_conservation LocalStar.Wired.dtn_unit_current
  LocalStar.Wired.wiredR_tail LocalStar.Wired.wiredR_isModulus LocalStar.Wired.wiredR_class
  LocalStar.Wired.wiredR_converges LocalStar.Wired.wiredR_limit_unique
  LocalStar.Wired.wiredG_tail LocalStar.Wired.wiredG_isModulus LocalStar.Wired.wiredG_class
  LocalStar.Wired.wiredG_converges LocalStar.Wired.wiredG_limit_unique
  LocalStar.Wired.dtnMat_tail LocalStar.Wired.dtnEntry_isModulus LocalStar.Wired.dtnEntry_class
  LocalStar.Wired.dtnMat_converges LocalStar.Wired.dtnMat_limit_unique
  LocalStar.Wired.dtnInf_psd LocalStar.Wired.infLap_local LocalStar.Wired.infLap_agrees
  LocalStar.Wired.wired_ne_unshorted
  LocalStar.WiredResistanceIdentities.test_b4_Rinf LocalStar.WiredResistanceIdentities.test_b4_Ginf
  LocalStar.WiredResistanceIdentities.test_b4_R_limit LocalStar.WiredResistanceIdentities.test_b4_G_limit
  LocalStar.WiredResistanceIdentities.test_b4_dtn_converges LocalStar.WiredResistanceIdentities.test_b4_consistency

  LocalStar.sumL_eq_sumList LocalStar.sumL_perm LocalStar.sumL_sub_carrier
  LocalStar.FTree.mem_edges_iff LocalStar.FTree.edges_nodup LocalStar.FTree.edge_unique_parent
  LocalStar.FTree.anchor_no_parent_edge LocalStar.FTree.walk_to_anchor LocalStar.FTree.connected
  LocalStar.FTree.tree_no_cycle LocalStar.FTree.mem_edges_congr LocalStar.FTree.lapT_eq
  LocalStar.FTree.actT_eq LocalStar.FTree.green LocalStar.FTree.pair_self_eq_energy
  LocalStar.FTree.lapT_symm LocalStar.FTree.actT_symm LocalStar.FTree.lapT_row_sum
  LocalStar.FTree.lapT_out_left LocalStar.FTree.actT_const LocalStar.FTree.energyT_nonneg
  LocalStar.FTree.energyT_eq_zero_iff LocalStar.FTree.actT_eq_zero_iff
  LocalStar.FTree.energyT_grounded_pos LocalStar.FTree.energyT_const LocalStar.FTree.lapT_singleton
  LocalStar.FTree.starOp_eq_starT LocalStar.FTree.lapT_assembly LocalStar.FTree.actT_assembly
  LocalStar.FTree.starT_support LocalStar.FTree.starT_leaf LocalStar.FTree.net_current_zero
  LocalStar.FTree.potentials_agree_overlap LocalStar.FTree.lapT_congr_verts
  LocalStar.FTree.actT_congr_verts LocalStar.FTree.energyT_congr_verts
  LocalStar.FTree.harm_zero_unique LocalStar.FTree.harm_unique LocalStar.FTree.pivot_eq_energy
  LocalStar.FTree.pivot_pos LocalStar.FTree.ext_spec LocalStar.FTree.harm_spec
  LocalStar.FTree.harm_eq LocalStar.FTree.harm_energy_min LocalStar.FTree.harm_congr_data
  LocalStar.FTree.harm_congr_B LocalStar.FTree.harm_const LocalStar.FTree.dtn_eq_of_harm
  LocalStar.FTree.dtnMat_row_zero LocalStar.FTree.dtnMat_col_zero LocalStar.FTree.dtn_repr
  LocalStar.FTree.dtn_repr' LocalStar.FTree.dtn_terminal_carrier LocalStar.FTree.dtnMat_gram
  LocalStar.FTree.dtnMat_symm LocalStar.FTree.dtnMat_row_sum LocalStar.FTree.dtn_energy
  LocalStar.FTree.dtn_psd LocalStar.FTree.dtn_kernel LocalStar.FTree.dtn_grounded_pos
  LocalStar.FTree.dtnMat_singleton LocalStar.FTree.dtnMat_full LocalStar.FTree.dtnMat_congr_verts
  LocalStar.FTree.dtnMat_congr_B LocalStar.FTree.dtn_pivot_pos LocalStar.FTree.dtn_schur_step
  LocalStar.FTree.harm_step_invariance LocalStar.FTree.energy_step_invariance
  LocalStar.FTree.schurSeq_dtn LocalStar.FTree.schur_eq_dtn LocalStar.FTree.schur_order_independent
  LocalStar.FTree.schur_empty_interior LocalStar.FTree.schur_pivots_pos LocalStar.FTree.effG_pos
  LocalStar.FTree.effR_pos LocalStar.FTree.dtnMat_pair_pq LocalStar.FTree.effR_measured
  LocalStar.FTree.unit_experiment_exists LocalStar.FTree.effR_preserved LocalStar.FTree.lapT_glue
  LocalStar.FTree.energyT_glue LocalStar.FTree.actT_glue LocalStar.FTree.dtnMat_glue
  LocalStar.FTree.glue_reduce LocalStar.FTree.glue_reduce_schur LocalStar.FTree.lapT_starTree
  LocalStar.FTree.lapT_starTree_embed LocalStar.FTree.twoStar_edges_iff
  LocalStar.FTree.lapT_twoStar_eq_K1 LocalStar.FTree.lapT_twoStar_assembly
  LocalStar.FTree.starT_twoStar_left LocalStar.FTree.starT_twoStar_right
  LocalStar.FTree.K1_eq_add_via_assembly LocalStar.FTree.twoStar_pivot
  LocalStar.FTree.twoStar_shared_elim LocalStar.FTree.twoStar_clique
  LocalStar.FTree.starTree_center_elim LocalStar.FiniteTreeCertificatesAndExamples.test_singleton_lap
  LocalStar.FiniteTreeCertificatesAndExamples.test_singleton_dtn LocalStar.FiniteTreeCertificatesAndExamples.test_path3_schur
  LocalStar.FiniteTreeCertificatesAndExamples.test_path3_resistance LocalStar.FiniteTreeCertificatesAndExamples.test_section_nonroot
  LocalStar.FiniteTreeCertificatesAndExamples.test_section_no_incoming LocalStar.FiniteTreeCertificatesAndExamples.test_section_center_elim
  LocalStar.FiniteTreeCertificatesAndExamples.test_pruned_order LocalStar.FiniteTreeCertificatesAndExamples.test_pruned_dtn
  LocalStar.FiniteTreeCertificatesAndExamples.test_pruned_pivots_pos LocalStar.FiniteTreeCertificatesAndExamples.test_pruned_pivot_values
  LocalStar.FiniteTreeCertificatesAndExamples.test_pruned_values LocalStar.FiniteTreeCertificatesAndExamples.test_pruned_direct
  LocalStar.FiniteTreeCertificatesAndExamples.test_pruned_resistance LocalStar.FiniteTreeCertificatesAndExamples.test_pruned_resistance'
  LocalStar.FiniteTreeCertificatesAndExamples.test_pruned_path LocalStar.FiniteTreeCertificatesAndExamples.test_twoStar_pivot4
  LocalStar.FiniteTreeCertificatesAndExamples.test_twoStar_clique4 LocalStar.FiniteTreeCertificatesAndExamples.test_isolated4
  LocalStar.FiniteTreeCertificatesAndExamples.test_one_fifth_ne_one_fourth LocalStar.FiniteTreeCertificatesAndExamples.test_twoStar_pivot1
  LocalStar.FiniteTreeCertificatesAndExamples.test_twoStar_pivot2 LocalStar.FiniteTreeCertificatesAndExamples.test_glue
  LocalStar.FiniteTreeCertificatesAndExamples.test_glue_energy LocalStar.FTree.belowB_iff LocalStar.FTree.dE_phi
  LocalStar.FTree.actT_phi LocalStar.FTree.seriesR_eq_count LocalStar.FTree.effR_eq_seriesR
  LocalStar.FTree.walk_crosses_sep LocalStar.FTree.nodup_walk_sep LocalStar.FTree.nodup_walk_exists
  LocalStar.FTree.effR_eq_path_length LocalStar.FiniteTreeCertificatesAndExamples.test_pruned_path_resistance
  LocalStar.FiniteTreeCertificatesAndExamples.test_pruned_series


#local_star_axioms
  LocalStar.adjacent_overlap LocalStar.energy_eq_zero_iff LocalStar.grounded_energy_pos
  LocalStar.resistance_leaf_leaf LocalStar.gramRes_pos_def LocalStar.harmExt_unique
  LocalStar.dtnMat_center_eliminated LocalStar.respP_kernel LocalStar.stepwise_eq_direct
  LocalStar.commPP_nonzero_iff LocalStar.commRP_nonzero_iff LocalStar.reps_count
  LocalStar.reps_count_four LocalStar.census_nonzero_four LocalStar.census_zero_four
  LocalStar.inUnion_iff LocalStar.K1_eq_add LocalStar.kirchhoff_shared
  LocalStar.clique_conductance LocalStar.schur_response LocalStar.C12_zero_one
  LocalStar.C12_nonzero_iff LocalStar.growth_comm_ge_two
  LocalStar.Wired.path_resistance LocalStar.Wired.wiredPot_exp LocalStar.Wired.branch_exp
  LocalStar.Wired.exp_root_unique LocalStar.Wired.wiredR_measured LocalStar.Wired.nodeExp_unique
  LocalStar.Wired.wiredR_succ LocalStar.Wired.wiredR_closed LocalStar.Wired.Rinf_sub_wiredR
  LocalStar.Wired.wiredR_one LocalStar.Wired.wiredG_sub LocalStar.Wired.hext_unique
  LocalStar.Wired.dtnMat_eq LocalStar.Wired.dtn_kernel LocalStar.Wired.wiredR_isModulus
  LocalStar.Wired.wiredR_class LocalStar.Wired.wiredR_limit_unique LocalStar.Wired.wiredG_class
  LocalStar.Wired.wiredG_limit_unique LocalStar.Wired.dtnMat_converges
  LocalStar.Wired.dtnMat_limit_unique LocalStar.WiredResistanceIdentities.test_b4_R_limit
  LocalStar.WiredResistanceIdentities.test_b4_G_limit
  LocalStar.FTree.mem_edges_iff LocalStar.FTree.edge_unique_parent LocalStar.FTree.walk_to_anchor
  LocalStar.FTree.lapT_assembly LocalStar.FTree.starOp_eq_starT LocalStar.FTree.actT_assembly
  LocalStar.FTree.energyT_eq_zero_iff LocalStar.FTree.actT_eq_zero_iff
  LocalStar.FTree.energyT_grounded_pos LocalStar.FTree.harm_unique LocalStar.FTree.ext_spec
  LocalStar.FTree.pivot_pos LocalStar.FTree.harm_energy_min LocalStar.FTree.dtn_repr
  LocalStar.FTree.dtnMat_symm LocalStar.FTree.dtnMat_row_sum LocalStar.FTree.dtn_psd
  LocalStar.FTree.dtn_kernel LocalStar.FTree.dtnMat_singleton LocalStar.FTree.dtnMat_full
  LocalStar.FTree.dtnMat_congr_verts LocalStar.FTree.dtn_pivot_pos LocalStar.FTree.dtn_schur_step
  LocalStar.FTree.schurSeq_dtn LocalStar.FTree.schur_eq_dtn LocalStar.FTree.schur_order_independent
  LocalStar.FTree.schur_pivots_pos LocalStar.FTree.effR_measured LocalStar.FTree.effR_preserved
  LocalStar.FTree.dtnMat_glue LocalStar.FTree.glue_reduce LocalStar.FTree.glue_reduce_schur
  LocalStar.FTree.lapT_twoStar_eq_K1 LocalStar.FTree.K1_eq_add_via_assembly
  LocalStar.FTree.twoStar_shared_elim LocalStar.FTree.twoStar_clique
  LocalStar.FTree.starTree_center_elim LocalStar.FiniteTreeCertificatesAndExamples.test_pruned_values
  LocalStar.FiniteTreeCertificatesAndExamples.test_pruned_direct LocalStar.FiniteTreeCertificatesAndExamples.test_pruned_resistance
  LocalStar.FiniteTreeCertificatesAndExamples.test_one_fifth_ne_one_fourth LocalStar.FiniteTreeCertificatesAndExamples.test_glue
  LocalStar.FTree.effR_eq_seriesR LocalStar.FTree.effR_eq_path_length

#local_star_require
  LocalStar.Ground.Tfull_mem LocalStar.Ground.Tfull_nested LocalStar.Ground.Tfull_edge_iff
  LocalStar.Ground.level_count LocalStar.Ground.cutoff_admissible LocalStar.Ground.admissible_mono
  LocalStar.Shunt.harmS_unique LocalStar.Shunt.harmS_spec LocalStar.Shunt.harmS_energy_min
  LocalStar.Shunt.dtnMatS_symm LocalStar.Shunt.dtnS_pos_of_shunt LocalStar.Shunt.schurS_eq_dtnS
  LocalStar.Shunt.schurS_order_independent LocalStar.Shunt.schurS_pivots_pos
  LocalStar.Shunt.harmS_pt_bounds LocalStar.Shunt.dtnMatS_sub
  LocalStar.Ground.grounded_exists LocalStar.Ground.grounded_unique
  LocalStar.Ground.grounded_energy_min LocalStar.Ground.Kgr_measured LocalStar.Ground.Kgr_symm
  LocalStar.Ground.Kgr_schur LocalStar.Ground.Kgr_pivots_pos LocalStar.Ground.Kgr_energy
  LocalStar.Ground.Kgr_pos_def LocalStar.Ground.Kfree_singleton
  LocalStar.Ground.ground_to_shunt LocalStar.Ground.shunt_step LocalStar.Ground.tailMap_zero
  LocalStar.Ground.tailMap_Ginf LocalStar.Ground.resistance_fixed_unique
  LocalStar.Ground.tail_conductance_tail LocalStar.Ground.branches_decoupled
  LocalStar.Ground.branch_shunt_diag LocalStar.Ground.Kgr_eq_Kcore LocalStar.Ground.Kgr_eq_Kcore'
  LocalStar.Ground.Kgr_succ LocalStar.Ground.Kcore_schur LocalStar.Ground.Kcore_pivots_pos
  LocalStar.Ground.tail_shunt_measured
  LocalStar.Ground.Kcore_stability LocalStar.Ground.Kgr_error LocalStar.Ground.Kgr_tail
  LocalStar.Ground.KcoreInf_indep
  LocalStar.Ground.Klim_eq LocalStar.Ground.Klim_tail LocalStar.Ground.Klim_converges
  LocalStar.Ground.Klim_unique_real LocalStar.Ground.Klim_unique LocalStar.Ground.KlimSeq_class
  LocalStar.Ground.Klim_symm LocalStar.Ground.Klim_pos_def LocalStar.Ground.Klim_diag_pos
  LocalStar.Ground.Kgr_schur_compat LocalStar.Ground.Klim_schur_compat
  LocalStar.Ground.Klim_schur_pivot_pos LocalStar.Ground.Klim_root LocalStar.Ground.free_ne_grounded
  LocalStar.Ground.Klim_two LocalStar.Ground.Klim_two_schur
  LocalStar.GroundedResponseIdentities.test4_root_limit LocalStar.GroundedResponseIdentities.test2_root_limit
  LocalStar.GroundedResponseIdentities.test4_free_vs_grounded LocalStar.GroundedResponseIdentities.test4_root_n2
  LocalStar.GroundedResponseIdentities.test4_two_values LocalStar.GroundedResponseIdentities.test4_two_value_cutoff3
  LocalStar.GroundedResponseIdentities.test4_two_schur LocalStar.GroundedResponseIdentities.test2_two_values
  LocalStar.GroundedResponseIdentities.test4_two_pivot LocalStar.GroundedResponseIdentities.test4_pos_def

#local_star_require
  LocalStar.Green.eq_of_mv_eq LocalStar.Green.rinv_symm LocalStar.Green.rinv_left
  LocalStar.Green.mv_rinv LocalStar.Green.rinv_pos_def LocalStar.Green.rinv_unique
  LocalStar.Green.csing_pos LocalStar.Green.gcol_act LocalStar.Green.Kcore_gcol
  LocalStar.Green.coreInv_right LocalStar.Green.Kcore_posDef
  LocalStar.Green.solveK_spec LocalStar.Green.Ksol_unique LocalStar.Green.Ksol_eq_solveK
  LocalStar.Green.Ginv_unique LocalStar.Green.Ginv_right LocalStar.Green.Ginv_left
  LocalStar.Green.Ginv_symm LocalStar.Green.Ginv_pos_def LocalStar.Green.Ginv_diag_pos
  LocalStar.Green.Ginv_out_left LocalStar.Green.Ginv_out_right
  LocalStar.Green.schurStep_solve LocalStar.Green.schurSeq_solve LocalStar.Green.Klim_schur_sub
  LocalStar.Green.Ginv_projective
  LocalStar.Green.sumL_witness LocalStar.Green.Gb_indep LocalStar.Green.Ginv_enum_indep
  LocalStar.Green.Gb_symm LocalStar.Green.Gb_diag_pos LocalStar.Green.QB_Gb LocalStar.Green.Gb_pos_def
  LocalStar.Green.Green_witness LocalStar.Green.Green_congr LocalStar.Green.Green_add
  LocalStar.Green.Green_smul LocalStar.Green.Green_linear LocalStar.Green.pairG_symm
  LocalStar.Green.pairG_pos LocalStar.Green.pairG_eq_QB LocalStar.Green.Klim_row_local
  LocalStar.Green.Green_kirchhoff LocalStar.Green.Gb_kirchhoff LocalStar.Green.infLap_const
  LocalStar.Green.poisson_not_unique
  LocalStar.Green.gcol_eq_Gb LocalStar.Green.corePot_act LocalStar.Green.core_energy
  LocalStar.Green.wgr_solves LocalStar.Green.Ugr_solution LocalStar.Green.Egr_energy
  LocalStar.Green.variational LocalStar.Green.Kcore_QB_mono LocalStar.Green.energy_le_limit
  LocalStar.Green.energy_tail LocalStar.Green.energy_converges LocalStar.Green.task05_principal
  LocalStar.Green.Ginv_two LocalStar.Green.Ginv_two_cc LocalStar.Green.Ginv_root
  LocalStar.Green.two_projective_regression LocalStar.Green.root_row_explicit
  LocalStar.GreenTests.test4_Ginv_values LocalStar.GreenTests.test4_Ginv_explicit
  LocalStar.GreenTests.test4_product LocalStar.GreenTests.test4_projective
  LocalStar.GreenTests.test4_root_row LocalStar.GreenTests.test4_nonroot
  LocalStar.GreenTests.test4_pairing_unit LocalStar.GreenTests.test2_Ginv_values
  LocalStar.GreenTests.test2_root_row LocalStar.GreenTests.test2_nonroot
  LocalStar.GreenTests.test2_not_unique

#local_star_require
  LocalStar.Energy.ebil0_eq LocalStar.Energy.ebil0_comm LocalStar.Energy.ebil0_congr
  LocalStar.Energy.ebil0_add_left LocalStar.Energy.ebil0_smul_left LocalStar.Energy.energy0_nonneg
  LocalStar.Energy.energy0_eq_energyT LocalStar.Energy.pair0_eq LocalStar.Energy.energy0_zext
  LocalStar.Energy.energy0_pos_def LocalStar.Energy.coercive_lower LocalStar.Energy.coercive_upper
  LocalStar.Energy.coercive_bounds LocalStar.Energy.cLow_pos LocalStar.Energy.ballPot_energy
  LocalStar.Energy.ballPot_pair LocalStar.Energy.no_uniform_coercivity_b1
  LocalStar.Energy.not_coercive_b1 LocalStar.Energy.energy0_pos_def_b1
  LocalStar.Green.ugr_vanish LocalStar.Green.ugr_energy LocalStar.Green.ugr_cross
  LocalStar.Green.ugr_cross_nested LocalStar.Green.ugr_pythagoras LocalStar.Green.ugr_tail
  LocalStar.Green.ugr_cauchy
  LocalStar.Energy.MRel.refl LocalStar.Energy.MRel.symm LocalStar.Energy.MRel.trans
  LocalStar.Energy.MC.add_resp LocalStar.Energy.MC.neg_resp LocalStar.Energy.embed_faithful
  LocalStar.Energy.MC.pair_resp LocalStar.Energy.cpair_comm LocalStar.Energy.cpair_add_left
  LocalStar.Energy.cpair_neg_left LocalStar.Energy.cpair_embed LocalStar.Energy.cnorm2_nonneg
  LocalStar.Energy.density LocalStar.Energy.cpair_self_eq_zero LocalStar.Energy.Tower.converges
  LocalStar.Energy.energyForm_definite LocalStar.Energy.eval_sq_le LocalStar.Energy.eval_small
  LocalStar.Energy.evalC_embed LocalStar.Energy.energy_evalBound
  LocalStar.Green.uphi_eq LocalStar.Green.uphi_congr LocalStar.Green.evalC_uphi
  LocalStar.Green.ugr_pointwise LocalStar.Green.cpair_uphi LocalStar.Green.cnorm2_uphi
  LocalStar.Green.weak_identity LocalStar.Green.weak_unique
  LocalStar.Energy.l2Form_definite LocalStar.Energy.transfer_transfer
  LocalStar.Energy.cnorm2_transfer_le LocalStar.Energy.cnorm2_transfer_ge
  LocalStar.Energy.l2Energy_le LocalStar.Energy.l2Energy_ge LocalStar.Energy.l2Energy_bounds
  LocalStar.Energy.l2EPair_embed LocalStar.Energy.form_closable LocalStar.Energy.fdNorm_split
  LocalStar.Energy.fd_l2_left LocalStar.Energy.fd_l2_right LocalStar.Energy.he_l2_left
  LocalStar.Energy.he_l2_right LocalStar.Energy.fd_tracked_complete
  LocalStar.Energy.task06_A3 LocalStar.Energy.task06_cross LocalStar.Energy.task06_green
  LocalStar.Energy.task06_closed
  LocalStar.DeltaEnergyWitnesses.test2_A3 LocalStar.DeltaEnergyWitnesses.test4_A3 LocalStar.DeltaEnergyWitnesses.root_Egr
  LocalStar.DeltaEnergyWitnesses.test2_root LocalStar.DeltaEnergyWitnesses.test4_root
  LocalStar.DeltaEnergyWitnesses.test2_nonroot_cross LocalStar.DeltaEnergyWitnesses.test4_nonroot_cross
  LocalStar.DeltaEnergyWitnesses.test2_nonroot_pairG LocalStar.DeltaEnergyWitnesses.test2_root_pairG
  LocalStar.DeltaEnergyWitnesses.test2_distinction
  LocalStar.Energy.cdist2_comm LocalStar.Energy.cdist2_tri LocalStar.Energy.cdist2_embed
  LocalStar.Energy.eq_of_cdist2_eq_zero LocalStar.Energy.comp_limit_unique
  LocalStar.Energy.exists_approx LocalStar.Energy.convMod_of_converges
  LocalStar.Energy.completeMod_iff_complete LocalStar.Energy.converges_of_approxData
  LocalStar.Energy.complete_of_approx LocalStar.Energy.approx_of_complete
  LocalStar.Energy.complete_iff_approx LocalStar.Energy.approx_of_cauchyLifting
  LocalStar.Energy.complete_of_cauchyLifting LocalStar.Energy.complete_of_finPotChoice
  LocalStar.Energy.modFree_of_choiceNN LocalStar.Energy.complete_of_exists_lift
  LocalStar.Energy.lineC_close LocalStar.Energy.lineC_cauchy LocalStar.Energy.evalC_close
  LocalStar.Energy.evalC_lineC LocalStar.Energy.scalarApprox_of_compApprox
  LocalStar.Energy.scalarComplete_of_compComplete LocalStar.Energy.cdist2_transfer_le
  LocalStar.Energy.cauchyMod_transfer LocalStar.Energy.complete_transfer
  LocalStar.Energy.fd_complete_iff_l2 LocalStar.Energy.he_complete_iff_l2
  LocalStar.Energy.formClosed_iff_l2 LocalStar.Energy.l2_scalar LocalStar.Energy.formClosed_scalar
  LocalStar.Energy.he_scalar LocalStar.Energy.task07_generic LocalStar.Energy.task07_spaces
  LocalStar.Energy.task07_preserved
  LocalStar.CompletenessTests.test_line_eval LocalStar.CompletenessTests.test_dist_delta
  LocalStar.CompletenessTests.test_line_l2 LocalStar.CompletenessTests.test_embedded_complete
  LocalStar.CompletenessTests.test_b1 LocalStar.CompletenessTests.test_b2
  LocalStar.CompletenessTests.test_b4

#local_star_require
  LocalStar.Scalar.searchFirst_spec LocalStar.Scalar.searchAbove_spec LocalStar.Scalar.acc_of_exists
  LocalStar.Scalar.pairDec_surj LocalStar.Scalar.pairDec_snd_le
  LocalStar.Scalar.located_pointwise LocalStar.Scalar.binaryChoice_of_choiceNN
  LocalStar.Scalar.locatedChoice_of_binaryChoice LocalStar.Scalar.exists_good
  LocalStar.Scalar.approxOfBits_close LocalStar.Scalar.seqApprox_of_locatedChoice
  LocalStar.Scalar.liftSeq_class LocalStar.Scalar.seqLifting_of_seqApprox
  LocalStar.Scalar.decideBit_spec LocalStar.Scalar.locatedChoice_of_seqLifting
  LocalStar.Scalar.locatedChoice_tfae LocalStar.Scalar.cauchyApprox_of_locatedChoice
  LocalStar.Scalar.complete_of_locatedChoice LocalStar.Scalar.complete_of_binaryChoice
  LocalStar.Scalar.scalar_complete_of_locatedChoice LocalStar.Scalar.scalar_complete_of_binaryChoice
  LocalStar.Scalar.scalar_locatedChoice_tfae
  LocalStar.Energy.exists_codeGood LocalStar.Energy.compSeqApprox_of_locatedChoice
  LocalStar.Energy.compComplete_of_locatedChoice LocalStar.Energy.compComplete_of_binaryChoice
  LocalStar.Energy.l2_sandwich LocalStar.Energy.exists_dyad_rat LocalStar.Energy.exists_code_list
  LocalStar.Energy.sq_budget LocalStar.Energy.l2_denseCodes
  LocalStar.Energy.l2_complete_of_locatedChoice' LocalStar.Energy.formClosed_of_locatedChoice'
  LocalStar.Energy.he_complete_of_locatedChoice' LocalStar.Energy.l2_complete_of_binaryChoice
  LocalStar.Energy.formClosed_of_binaryChoice LocalStar.Energy.he_complete_of_binaryChoice
  LocalStar.Energy.l2_complete_between LocalStar.Energy.l2_complete_of_seqLifting
  LocalStar.ScalarTests.test_search LocalStar.ScalarTests.test_located_point
  LocalStar.ScalarTests.task08_scalar LocalStar.ScalarTests.task08_spaces
  LocalStar.ScalarTests.test_b1 LocalStar.ScalarTests.test_b2 LocalStar.ScalarTests.test_b4

#local_star_require
  LocalStar.Scalar.clampQ_le_of LocalStar.Scalar.le_clampQ_of LocalStar.Scalar.abs_clampQ_sub
  LocalStar.Scalar.clampR LocalStar.Scalar.ofQ_le_clampR LocalStar.Scalar.clampR_le_ofQ
  LocalStar.Scalar.clampR_le_of LocalStar.Scalar.le_clampR_of LocalStar.Scalar.lt_of_lt_clampR
  LocalStar.Scalar.lt_of_clampR_lt LocalStar.Scalar.CauchyPointApprox
  LocalStar.Scalar.cauchyPointApprox_of_seqApprox LocalStar.Scalar.cauchyApprox_of_cauchyPointApprox
  LocalStar.Scalar.encSeq LocalStar.Scalar.encSeq_nonneg LocalStar.Scalar.encSeq_le
  LocalStar.Scalar.encSeq_cauchy LocalStar.Scalar.decode_true LocalStar.Scalar.decode_false
  LocalStar.Scalar.locatedChoice_of_cauchyPointApprox
  LocalStar.Scalar.cauchyPointApprox_iff_locatedChoice
  LocalStar.Scalar.cauchyPointApprox_iff_idSchedule LocalStar.Scalar.approxData_of_same_limit
  LocalStar.Scalar.approxData_encSeq_trivial LocalStar.Scalar.uniqueBit
  LocalStar.Scalar.boolChoice_of_unique LocalStar.Scalar.locatedChoice_of_separated
  LocalStar.Scalar.scalar_locatedChoice_of_cauchyPointApprox
  LocalStar.Scalar.scalar_cauchyPointApprox_iff_locatedChoice LocalStar.Scalar.scalar_strength_chain
  LocalStar.Scalar.open_implication_iff LocalStar.Scalar.test_separated_forced
  LocalStar.Scalar.test_encSeq_unbounded

#local_star_axioms
  LocalStar.Scalar.locatedChoice_of_cauchyPointApprox
  LocalStar.Scalar.cauchyPointApprox_iff_locatedChoice LocalStar.Scalar.approxData_of_same_limit
  LocalStar.Scalar.approxData_encSeq_trivial LocalStar.Scalar.boolChoice_of_unique
  LocalStar.Scalar.locatedChoice_of_separated LocalStar.Scalar.open_implication_iff

#local_star_require
  LocalStar.comm_eq_comm_sub LocalStar.delta_symm_comm_skew LocalStar.comm_eq_wedge_of_product
  LocalStar.opMul_respR_respR LocalStar.comm_respR_wedge LocalStar.comm_respR_wedge_nested
  LocalStar.opMul_respR_respP LocalStar.comm_respR_respP_wedge LocalStar.wedge_indep
  LocalStar.wedge_range LocalStar.wedge_kernel LocalStar.wedge_not_zero LocalStar.dualPair_RR
  LocalStar.commRR_range LocalStar.commRR_indep LocalStar.commRR_kernel LocalStar.dualPair_RP
  LocalStar.commRP_range LocalStar.commRP_indep LocalStar.commRP_kernel
  LocalStar.chain_step_zero_iff LocalStar.chain_family_zero_iff LocalStar.chain_family_wedge
  LocalStar.chain_step_reverse LocalStar.mandatory_RR_entry LocalStar.mandatory_RR_nonzero
  LocalStar.mandatory_RR_entry_rev LocalStar.mandatory_PP_zero LocalStar.mandatory_P_single_zero
  LocalStar.nested_RR_nonzero LocalStar.nested_PP_zero LocalStar.rel_exactly_one
  LocalStar.relEq_iff LocalStar.relFwd_iff LocalStar.relBwd_iff LocalStar.relDisj_iff
  LocalStar.relOver_iff LocalStar.commPP_nonzero_iff_over LocalStar.commRP_nonzero_iff_class
  LocalStar.commRR_zero_iff_class LocalStar.table_RR LocalStar.table_PP LocalStar.table_RP
  LocalStar.table_PR LocalStar.comm_rowZero LocalStar.lt_decomp LocalStar.ttS_skew
  LocalStar.dot_cact_skew LocalStar.inS_eq_zero_of_orth LocalStar.ltA_RR LocalStar.ltA_RR_zero_iff
  LocalStar.tt_cwedge_zero_iff LocalStar.tt_ind_zero_iff LocalStar.ttS_RR_zero_iff
  LocalStar.ltA_PP_zero LocalStar.ttS_PP_zero_iff LocalStar.ttS_PP_zero_iff_class
  LocalStar.comp_RP_eq LocalStar.ltA_RP_zero_iff LocalStar.ttS_RP_zero_iff LocalStar.lin_repr
  LocalStar.coef_unique LocalStar.respDual_lin LocalStar.respDual_symm LocalStar.respDual_matrix
  LocalStar.respDual_zero_iff LocalStar.respDualR_kernel LocalStar.respDualR_image
  LocalStar.respDualR_gauge LocalStar.respDualP_kernel LocalStar.respDualP_image
  LocalStar.transverse_pairing_eq LocalStar.transverse_nondegenerate LocalStar.frame_expand
  LocalStar.transverse_duality LocalStar.transverse_duality_unique LocalStar.respR_harm_eq_respP
  LocalStar.dual_schur_compat LocalStar.dual_schur_restriction LocalStar.dual_schur_pullback
  LocalStar.skewForm_alt LocalStar.skewForm_gauge_left LocalStar.skewForm_gauge_right LocalStar.skewForm_wedge
  LocalStar.skewForm_RR LocalStar.skewForm_kernel LocalStar.cwedge_sq_plane LocalStar.cwedge_normalized
  LocalStar.cwedge_normalization_needs_square LocalStar.skew_sq_neg_isometry
  LocalStar.gramDet_mandatory LocalStar.mandatory_complex_plane LocalStar.mandatory_complex_b2
  LocalStar.no_complex_rowZero LocalStar.no_complex_PP LocalStar.no_complex_T2
  LocalStar.no_canonical_complex LocalStar.no_descent_projS LocalStar.measured_unique
  LocalStar.measured_R_leaf_center LocalStar.measured_R_leaf_leaf LocalStar.measured_P_leaf_leaf
  LocalStar.no_P_center_experiment LocalStar.gram_R_offdiag LocalStar.gram_R_diag
  LocalStar.gram_P_offdiag LocalStar.gram_P_diag LocalStar.quad_IJ_pos
  LocalStar.effective_edge_not_primitive LocalStar.qv_mem_range LocalStar.respR_range_expand
  LocalStar.qv_indep LocalStar.pv_mem_range LocalStar.respP_range_expand LocalStar.pv_indep
  LocalStar.class_table_retained LocalStar.class_table_eliminated LocalStar.class_table_total
  LocalStar.FTree.depthQ_appL LocalStar.FTree.appL_cancel_right LocalStar.FTree.appL_split
  LocalStar.FTree.lca_below_anchor LocalStar.FTree.lca_mem LocalStar.FTree.effR_lca
  LocalStar.FTree.effR_depth_boundary LocalStar.FTree.diverge_last LocalStar.FTree.diverge_nil_left
  LocalStar.FTree.effR_depth_step
  LocalStar.FTree.effR_ge_one LocalStar.Green.klimCur_lin LocalStar.Green.klimPair_symm
  LocalStar.Green.klim_dual_injective LocalStar.Green.klim_dual_surjective
  LocalStar.Green.klim_dual_unique LocalStar.Green.klim_dual_inverse_projective
  LocalStar.Task10Tests.b2_RR_entry LocalStar.Task10Tests.b2_RR_entry_rev
  LocalStar.Task10Tests.b2_PP_zero LocalStar.Task10Tests.b2_complex_plane
  LocalStar.Task10Tests.b4_RR_entry LocalStar.Task10Tests.b4_RR_entry_rev
  LocalStar.Task10Tests.b4_PP_zero LocalStar.Task10Tests.b1_RR_commute
  LocalStar.Task10Tests.b1_C12_zero LocalStar.Task10Tests.b4_class_retained
  LocalStar.Task10Tests.b4_class_eliminated LocalStar.Task10Tests.b4_R_leaf_center
  LocalStar.Task10Tests.b4_R_leaf_leaf LocalStar.Task10Tests.b4_P_leaf_leaf
  LocalStar.Task10Tests.depth1_siblings LocalStar.Task10Tests.depth2_lca1
  LocalStar.Task10Tests.depth2_lca0 LocalStar.Task10Tests.depth3_lca2
  LocalStar.Task10Tests.depth3_lca1 LocalStar.Task10Tests.depth3_lca0

-- Task 10 continuation
#local_star_require
  LocalStar.respR_eig_kap LocalStar.respR_eig_T LocalStar.respR_eig_z LocalStar.respR_eig_absent
  LocalStar.respR_eig_one_iff LocalStar.respR_ret_kernel_iff LocalStar.respR_kernel_full
  LocalStar.respR_eig_top_iff LocalStar.respR_eig_other LocalStar.respR_empty_spec
  LocalStar.respR_decomp LocalStar.respR_decomp_unique LocalStar.transverse_basis
  LocalStar.respR_spectrum LocalStar.respR_eigenvalues_distinct LocalStar.respR_grounded_eig_iff
  LocalStar.respP_eig_kap LocalStar.respP_eig_one_iff LocalStar.respP_eig_other
  LocalStar.respP_ret_kernel_iff LocalStar.respP_kernel_full LocalStar.respP_decomp
  LocalStar.respP_decomp_unique LocalStar.respP_spectrum LocalStar.respP_single_spec
  LocalStar.T4_carrier LocalStar.no_complex_T4 LocalStar.no_complex_T4_matrix LocalStar.complex_T3
  LocalStar.perm_equiv_iff LocalStar.permEquiv_refl LocalStar.permEquiv_symm
  LocalStar.permEquiv_trans LocalStar.respR_perm LocalStar.respP_perm LocalStar.dtnMat_perm
  LocalStar.act_dtnMat_perm LocalStar.permOp_intertwine LocalStar.equiv_not_opEq
  LocalStar.opEq_not_equiv LocalStar.census9_count LocalStar.census9_admissible
  LocalStar.census9_distinct LocalStar.census9_cover LocalStar.census9_split
  LocalStar.census9_singletons LocalStar.census9_sizes LocalStar.FTree.lca_exists
  LocalStar.FTree.lca_unique LocalStar.FTree.lca_greatest LocalStar.FTree.lca_self
  LocalStar.FTree.lca_root LocalStar.FTree.lca_symm LocalStar.FTree.lca_three
  LocalStar.FTree.bdR_formula LocalStar.FTree.bdR_nonneg LocalStar.FTree.bdR_eq_zero_iff
  LocalStar.FTree.bdR_symm LocalStar.FTree.bdR_ultrametric LocalStar.FTree.bdR_root
  LocalStar.FTree.gramRoot_lca LocalStar.FTree.gramRef_formula LocalStar.FTree.gramRoot_eq_gcoord
  LocalStar.FTree.bdR_eq_coord_dist LocalStar.FTree.ecoord_indep LocalStar.FTree.gram_quad_eq
  LocalStar.FTree.gram_pos_def LocalStar.FTree.gram_kernel_trivial
  LocalStar.FTree.gramRoot_pos_def LocalStar.FTree.affine_indep LocalStar.FTree.affine_diff_indep
  LocalStar.FTree.levelL_affine_indep LocalStar.tr_incL LocalStar.tr_mul LocalStar.tr_comm
  LocalStar.tr_intertwine LocalStar.tr_zero_iff LocalStar.tr_skew LocalStar.K0_eq_tr
  LocalStar.local_comm_transport LocalStar.C10_not_transport LocalStar.C20_not_transport
  LocalStar.C12_transport_iff LocalStar.C10_compress_const LocalStar.act_comm_one
  LocalStar.C10_compress_not_local LocalStar.C10_compress_not_RR LocalStar.C10_compress_not_PP
  LocalStar.C10_compress_not_RP LocalStar.C10_compress_not_PR
  LocalStar.Green.completion_source_duality LocalStar.Green.completion_rep_eq
  LocalStar.ClassificationTests.level1_count LocalStar.ClassificationTests.level2_count
  LocalStar.ClassificationTests.level3_count LocalStar.ClassificationTests.census_b4_nine
  LocalStar.ClassificationTests.C12_transport_b1
  LocalStar.ClassificationTests.C12_not_transport_b2
  LocalStar.ClassificationTests.C12_not_transport_b4
  LocalStar.sigmaC_stutter LocalStar.sigmaC_append LocalStar.sigmaC_insert_repeat
  LocalStar.cseq_insert_repeat_ne LocalStar.sigmaC_refine LocalStar.sigmaC_refine_at
  LocalStar.sigmaC_exchange LocalStar.comm_triangle LocalStar.exactEq_endpoint
  LocalStar.endpoint_response LocalStar.respR_determines LocalStar.response_iff_endpoint
  LocalStar.respR_split LocalStar.sigmaR_refine LocalStar.sigmaR_refine_ne_iff
  LocalStar.commRR_disjoint_nonzero_iff LocalStar.sigmaR_exchange LocalStar.sigmaR_exchange_ne_iff
  LocalStar.cseqP_zero LocalStar.sigmaP_zero LocalStar.comm_relabel LocalStar.sigmaR_relabel
  LocalStar.commR_relabel LocalStar.twoHist_admissible LocalStar.twoHist_last_wedge
  LocalStar.two_child_endpoint LocalStar.two_child_response LocalStar.two_child_last_opposite
  LocalStar.two_child_last_nonzero LocalStar.two_child_sigma LocalStar.two_child_sigma_opposite
  LocalStar.endpoint_not_implies_sigma LocalStar.two_child_not_exact LocalStar.two_child_not_trans
  LocalStar.two_child_perm LocalStar.two_child_last_conj
  LocalStar.ordSigma_leaf LocalStar.ordSigma_injective LocalStar.ord_final_sigma_injective
  LocalStar.ordHist_injective LocalStar.singleSteps_iff_ord LocalStar.ordLast_wedge
  LocalStar.ordLast_eq LocalStar.ordLast_ne LocalStar.ord_permEq LocalStar.orders4_count
  LocalStar.orders4_valid LocalStar.orders4_distinct LocalStar.orders4_complete
  LocalStar.orders4_final LocalStar.orders4_sigma_iff LocalStar.orders4_trans_iff
  LocalStar.orders4_perm LocalStar.orders4_last_iff LocalStar.orders4_last_class_size
  LocalStar.FTree.sub_edges LocalStar.inducedLocal_admissible LocalStar.schedHist_nested
  LocalStar.sched_reconstruct LocalStar.interleave_ne LocalStar.interleave_locOrd
  LocalStar.interleave_verts LocalStar.interleave_static LocalStar.interleave_centers_ne
  LocalStar.sched_swap_adm_iff LocalStar.sched_swap_verts LocalStar.sched_dependent_not_swappable
  LocalStar.compose_left_first LocalStar.compose_right_first LocalStar.compose_opposite
  LocalStar.compose_left_eq_C10 LocalStar.compose_nonzero LocalStar.compose_intermediate_ne
  LocalStar.compose_same_final LocalStar.interface_first_ne LocalStar.interface_same_final
  LocalStar.interface_sigma_ne_one LocalStar.schedule_final LocalStar.scheduleα_sigma
  LocalStar.scheduleβ_sigma LocalStar.schedule_sigma_ne LocalStar.schedule_intermediate_ne
  LocalStar.FTree.attach_dtn_invariant
  LocalStar.IHist.mono_le LocalStar.IHist.eventually_list LocalStar.IHist.edge_exhaust
  LocalStar.IHist.cofinal LocalStar.cofinalEq_all LocalStar.same_union LocalStar.level_ne_shift
  LocalStar.IHist.local_stabilizes LocalStar.locSig_stable LocalStar.rootSig_stabilizes
  LocalStar.level_locSig_zero LocalStar.pert_locSig_value LocalStar.pert_locSig_nonzero
  LocalStar.stabilized_observable_history_dependent
  LocalStar.histJ_sq_ij LocalStar.histJ_sq_ji LocalStar.histJ_opposite LocalStar.histJ_orient
  LocalStar.histJ_orient_rev LocalStar.histJ_ne LocalStar.histJ_conj LocalStar.hist_skewForm_opposite
  LocalStar.hist_skewForm_ne LocalStar.hist_skewForm_degenerate LocalStar.hist_ltA_opposite
  LocalStar.hist_ltA_nonzero LocalStar.hist_ttS_opposite

#local_star_require
  LocalStar.FTree.proj_mem LocalStar.FTree.proj_of_mem LocalStar.FTree.proj_edge
  LocalStar.FTree.proj_edge' LocalStar.FTree.actT_projExt LocalStar.FTree.energyT_projExt
  LocalStar.FTree.isHarm_projExt LocalStar.FTree.harm_sub_proj LocalStar.FTree.energy_sub_trace
  LocalStar.FTree.dtnMat_sub_trace LocalStar.FTree.attach_dtn_general LocalStar.FTree.attach_dtn_at
  LocalStar.FTree.attach_dtn_at_terminal LocalStar.FTree.leaf_dtn_invariant
  LocalStar.FTree.mem_hullOf LocalStar.FTree.hullOf_contains LocalStar.FTree.hullOf_minimal
  LocalStar.FTree.hull_connected LocalStar.FTree.hull_contains LocalStar.FTree.hull_minimal
  LocalStar.FTree.hull_complement LocalStar.FTree.dtnMat_hull LocalStar.FTree.dtnMat_eq_freeResp
  LocalStar.FTree.dtnMat_two_trees
  LocalStar.opSumL_incs LocalStar.final_telescope LocalStar.state_telescope LocalStar.step_comm_incr
  LocalStar.sigmaC_increments LocalStar.sigmaC_zero_initial LocalStar.sigmaC_skew LocalStar.omega_skew
  LocalStar.omega_append LocalStar.incs_append LocalStar.omega_split_history
  LocalStar.omega_exchange_head LocalStar.omega_exchange LocalStar.sigmaC_exchange_incr
  LocalStar.sigmaL_reverse LocalStar.omega_reverse LocalStar.omega_pairComm LocalStar.sigmaC_pairComm
  LocalStar.sigmaC_pairComm_zero
  LocalStar.incs_ord LocalStar.ordSigma_omega LocalStar.comm_single_wedge LocalStar.comm_single_leaf
  LocalStar.omega_ord_injective LocalStar.complete_orders_static_vs_omega
  LocalStar.sigmaR_exchange_via_increments LocalStar.two_child_omega LocalStar.two_child_omega_opposite
  LocalStar.two_child_omega_entry LocalStar.two_child_omega_nonzero LocalStar.two_child_omega_conj
  LocalStar.cancel_example
  LocalStar.IHist.eventually_terminals LocalStar.IHist.eventually_root_anchored
  LocalStar.free_stabilization_at LocalStar.free_stabilization LocalStar.two_history_independence
  LocalStar.Kfree_stabilizes LocalStar.free_singleton_zero LocalStar.free_vs_grounded_root
  LocalStar.two_child_static_vs_historical LocalStar.static_vs_historical_exhaustive
  LocalStar.Task12Tests.test_b1_leaf LocalStar.Task12Tests.test_b1_value
  LocalStar.Task12Tests.test_b2_attach_interior LocalStar.Task12Tests.test_b2_attach_terminal
  LocalStar.Task12Tests.test_b2_attach_terminal_value LocalStar.Task12Tests.test_b2_new_terminal
  LocalStar.Task12Tests.test_b2_nonroot LocalStar.Task12Tests.test_b2_two_trees
  LocalStar.Task12Tests.test_free_vs_grounded LocalStar.Task12Tests.test_b4_omega_entry
  LocalStar.Task12Tests.test_b4_sigma_omega LocalStar.Task12Tests.test_b4_static_vs_historical
  LocalStar.Task12Tests.test_b4_conj LocalStar.Task12Tests.test_b4_complete_order
  LocalStar.Task12Tests.test_b4_cancel LocalStar.Task12Tests.test_b1_order

#local_star_require
  LocalStar.umul_neg_left LocalStar.umul_neg_right LocalStar.ucomm_add_right
  LocalStar.ucomm_neg_left LocalStar.ucomm_neg_right LocalStar.ucomm_sub_left
  LocalStar.ucomm_sub_right LocalStar.ucomm_zero_left LocalStar.ucomm_zero_right
  LocalStar.ucomm_congr_right LocalStar.ucomm_congr_left LocalStar.ucomm_triangle
  LocalStar.uSumL_appL LocalStar.uSumL_uIncs LocalStar.uSigma_increments
  LocalStar.uSigma_zero_initial LocalStar.uOmega_append LocalStar.uIncs_append
  LocalStar.uOmega_single LocalStar.uSigma_skew LocalStar.tr_add LocalStar.tr_neg LocalStar.tr_sub
  LocalStar.tr_zero LocalStar.uSumL_tr LocalStar.uSumL_congr LocalStar.uOmega_congr
  LocalStar.uIncs_tr LocalStar.uOmega_tr_list LocalStar.uOmega_tr LocalStar.uSigma_tr
  LocalStar.ucomm_Lright_Lleft LocalStar.starHist_same_final LocalStar.starHistL_sigma
  LocalStar.starHistR_sigma LocalStar.starHistL_omega LocalStar.starHistR_omega
  LocalStar.one_ne_neg_one LocalStar.starHist_omega_differ LocalStar.starHistL_cross
  LocalStar.starHistL_cross_new LocalStar.ucomm_disjoint_support
  LocalStar.edge_disjoint_not_commuting LocalStar.tr_ne_zero_witness
  LocalStar.cross_same_center_iff LocalStar.static_composition_control LocalStar.K0_lm
  LocalStar.K0_mm LocalStar.K1_rm_sum LocalStar.K1_rr_sum LocalStar.C12_entry_rl
  LocalStar.ifHistElim_sigma LocalStar.ifHistDirect_sigma LocalStar.ifHistDirect_omega
  LocalStar.ifHistElim_omega LocalStar.inv_succ_pos LocalStar.ifHistElim_omega_entry
  LocalStar.one_add_pos_ne_zero LocalStar.ifHistElim_omega_ne LocalStar.eq_zero_of_add_right_eq
  LocalStar.ifHist_sigma_ne LocalStar.uschurAt_K1 LocalStar.skew_diag_zero
  LocalStar.ucomm_pivot_zero LocalStar.historical_pivots_zero LocalStar.schurK0_left_left
  LocalStar.schurK0_right_row LocalStar.dropW_right_left LocalStar.schur_comm_incompatible
  LocalStar.comp_compF_tr LocalStar.transport_ltA LocalStar.transport_ttS
  LocalStar.C10_compress_not_rowZero LocalStar.uform_expand LocalStar.uform_antisymm
  LocalStar.uform_alt LocalStar.uform_degenerate LocalStar.uform_tr LocalStar.uact_congr_op
  LocalStar.uact_zero_fun LocalStar.uact_K0_const LocalStar.ucomm_const_kernel
  LocalStar.C10_const_kernel LocalStar.C20_const_kernel LocalStar.C12_const_kernel
  LocalStar.composed_forms_degenerate LocalStar.uact_indL LocalStar.uform_indR_indL
  LocalStar.starHist_form_opposite LocalStar.no_complex_of_const_kernel
  LocalStar.composed_no_complex LocalStar.transported_histJ_sq LocalStar.no_complex_zero_col
  LocalStar.dropC_col LocalStar.histJ_interface_no_descent LocalStar.Task13Tests.b1_same_final
  LocalStar.Task13Tests.b1_omega LocalStar.Task13Tests.b2_omega_differ
  LocalStar.Task13Tests.b4_omega_differ LocalStar.Task13Tests.b4_cross_new
  LocalStar.Task13Tests.b2_edge_disjoint_noncomm LocalStar.Task13Tests.b1_ifHist
  LocalStar.Task13Tests.b2_ifHist_ne LocalStar.Task13Tests.b4_ifHist
  LocalStar.Task13Tests.b1_schur_comm LocalStar.Task13Tests.b4_schur_comm
  LocalStar.Task13Tests.b4_pivots_zero LocalStar.Task13Tests.b1_C12_zero
  LocalStar.Task13Tests.b4_forms_degenerate LocalStar.Task13Tests.b4_form_history
  LocalStar.Task13Tests.b2_no_complex LocalStar.Task13Tests.b4_histJ_no_descent

#local_star_require
  LocalStar.PolyId.polyCheck_sound LocalStar.Zorn.qstar_preconditions LocalStar.Zorn.zBasis_span
  LocalStar.Zorn.zBasis_indep LocalStar.Zorn.Z4_ext LocalStar.Zorn.normZ_add LocalStar.Zorn.normZ_smul
  LocalStar.Zorn.polZ_nondegenerate LocalStar.Zorn.normZ_isotropic LocalStar.Zorn.normZ_indefinite
  LocalStar.Zorn.flat_ne_coordDual LocalStar.Zorn.vol_basis LocalStar.Zorn.vol_change_basis
  LocalStar.Zorn.frame_basis LocalStar.Zorn.vol_volD_inverse LocalStar.Zorn.crossDD_eval
  LocalStar.Zorn.crossTT_antisymm LocalStar.Zorn.crossDD_antisymm LocalStar.Zorn.cross_binet
  LocalStar.Zorn.toZ8_zmul LocalStar.Zorn.zmul_one_left LocalStar.Zorn.zmul_one_right
  LocalStar.Zorn.conjZ_conjZ LocalStar.Zorn.zmul_conjZ LocalStar.Zorn.conjZ_anti LocalStar.Zorn.normZ_mul
  LocalStar.Zorn.altZ_left LocalStar.Zorn.altZ_right LocalStar.Zorn.flexibleZ LocalStar.Zorn.assoc_witness
  LocalStar.Zorn.not_associative LocalStar.Zorn.zero_divisors LocalStar.Zorn.zmulSZ_composition_iff
  LocalStar.Zorn.theta_iso LocalStar.Zorn.opposite_ne LocalStar.Zorn.zorn_identification
  LocalStar.Zorn.composition_algebra LocalStar.Zorn.qJ_sq LocalStar.Zorn.JqJq LocalStar.Zorn.Jq_not_preserve_T
  LocalStar.Zorn.carriers_distinguished LocalStar.Zorn.norm_not_positive LocalStar.Zorn.vol_pull
  LocalStar.Zorn.sgnQ_comp LocalStar.Zorn.evenP_swap LocalStar.Zorn.actZ_zmulSZ LocalStar.Zorn.actZ_even_aut
  LocalStar.Zorn.actZ_odd_opp LocalStar.Zorn.theta_actZ_odd_aut LocalStar.Zorn.actZ_odd_not_aut
  LocalStar.Zorn.no_full_S4_equivariance LocalStar.Zorn.frameVol_eq LocalStar.Zorn.hist_orientation
  LocalStar.Zorn.hist_frame_basis LocalStar.Zorn.hist_even_count LocalStar.Zorn.hist_odd_count
  LocalStar.Zorn.hist_reverse LocalStar.Zorn.hist_swap_last LocalStar.Zorn.two_step_ambiguous
  LocalStar.Zorn.hist_three_determines LocalStar.Zorn.histVol_relabel LocalStar.Zorn.omegaH_normalised
  LocalStar.Zorn.prodH_eq_iff LocalStar.Zorn.prodH_iso LocalStar.Zorn.prodH_transport
  LocalStar.Zorn.static_response_no_orientation LocalStar.Zorn.derivZ_iff LocalStar.Zorn.trace_zero_of_skew
  LocalStar.Zorn.ttT_derivation LocalStar.Zorn.hist_ttT_derivation LocalStar.Zorn.derivation_one
  LocalStar.Zorn.derivation_L_coupling LocalStar.Zorn.longitudinal_obstruction
  LocalStar.Zorn.blockZ_extends_L LocalStar.Zorn.blockZ_extends_T LocalStar.Zorn.blockZ_not_derivation
  LocalStar.Zorn.hist_blockZ_not_derivation LocalStar.Zorn.derivNu_derivation
  LocalStar.Zorn.derivBe_derivation LocalStar.Zorn.derivNu_L_coupling LocalStar.Zorn.derivation_add
  LocalStar.Zorn.descends_iff LocalStar.Zorn.descends_unit_kernel LocalStar.Zorn.assoc_transport
  LocalStar.Zorn.assoc_nonzero_of_injective LocalStar.Zorn.actZ_even_assoc LocalStar.Zorn.zero_map_kills_assoc
  LocalStar.Zorn.respP_all_T LocalStar.Zorn.respP_all_ones LocalStar.Zorn.schurZ_LT
  LocalStar.Zorn.schurZ_not_kerIdeal LocalStar.Zorn.schurZ_not_descends LocalStar.Zorn.schurZ_not_multiplicative
  LocalStar.Zorn.interface_product_iff LocalStar.Zorn.interface_ambiguity LocalStar.Zorn.pair_not_composition
  LocalStar.Task14Tests.norm_values LocalStar.Task14Tests.q_square LocalStar.Task14Tests.assoc_value
  LocalStar.Task14Tests.history_orientations LocalStar.Task14Tests.transposition_odd
  LocalStar.Task14Tests.hist_derivation LocalStar.Task14Tests.hist_block_obstruction
  LocalStar.Task14Tests.nu_derivation LocalStar.Task14Tests.schur_no_descent
  LocalStar.Task14Tests.interface_identity_history
  LocalStar.Info.fiberEq_equivalence LocalStar.Info.FiberQ.mk_eq_iff LocalStar.Info.FiberQ.toY_injective
  LocalStar.Info.FiberQ.toY_image LocalStar.Info.factors_iff_quot LocalStar.Info.descend_unique
  LocalStar.Info.factors_iff_functional LocalStar.Info.global_of_section LocalStar.Info.Collision.not_factors
  LocalStar.Info.Collision.not_global LocalStar.Info.Collision.not_injective LocalStar.Info.Collision.comp
  LocalStar.Info.fiberEq_comp_injective LocalStar.Info.collision_resolved
  LocalStar.WordAlg.depth_appL LocalStar.WordAlg.appL_left_cancel LocalStar.WordAlg.appL_right_cancel
  LocalStar.WordAlg.lift_isHom LocalStar.WordAlg.lift_unique LocalStar.WordAlg.lift_letters
  LocalStar.WordAlg.mapL_injective LocalStar.WordAlg.appL_comm_iff LocalStar.WordAlg.two_letter_order
  LocalStar.WordAlg.empty_alphabet_word LocalStar.WordAlg.unary_appL_comm LocalStar.WordAlg.gen_injective
  LocalStar.WordAlg.gen_distinct LocalStar.WordAlg.act_appL LocalStar.WordAlg.gen_comp
  LocalStar.WordAlg.act_root_injective LocalStar.WordAlg.children_not_closed LocalStar.WordAlg.isDesc_antisymm
  LocalStar.WordAlg.edgeChild_image LocalStar.WordAlg.pathEnd_rootEdges LocalStar.WordAlg.rootEdges_injective
  LocalStar.WordAlg.dpath_root_endpoint
  LocalStar.PathInfo.pathSum_appL LocalStar.PathInfo.pathSum_fiber_iff LocalStar.PathInfo.unary_pathSum_bijective
  LocalStar.PathInfo.unary_factors LocalStar.PathInfo.pathSum_injective_iff LocalStar.PathInfo.branch_collision
  LocalStar.PathInfo.label_not_factor LocalStar.PathInfo.arity_collision LocalStar.PathInfo.arity_one_injective
  LocalStar.NumRep.pathLE_iff_isDesc LocalStar.NumRep.mkZP_fiber LocalStar.NumRep.mkZP_repZ
  LocalStar.NumRep.normPair_idem LocalStar.NumRep.pair_collision LocalStar.NumRep.zQuot_left
  LocalStar.NumRep.zQuot_right LocalStar.NumRep.ofF_fiber LocalStar.NumRep.frac_collision
  LocalStar.NumRep.mk_fiber LocalStar.NumRep.mk_surjective LocalStar.NumRep.unary_numer_ne_zero
  LocalStar.NumRep.mk_eq_ofF_toFrac LocalStar.NumRep.triple_collision LocalStar.NumRep.triple_denom_not_intrinsic
  LocalStar.NumRep.transfer_forgets_addresses LocalStar.NumRep.transfer_self LocalStar.NumRep.transfer_comp
  LocalStar.RayReal.prefixMap_injective LocalStar.RayReal.prefixAt_rayOfPrefixes
  LocalStar.RayReal.rayOfPrefixes_prefixAt LocalStar.RayReal.prefixMap_image LocalStar.RayReal.mkR_fiber
  LocalStar.RayReal.modulus_collision LocalStar.RayReal.seq_collision LocalStar.RayReal.ofQ_embedding
  LocalStar.RayReal.completeness_conditional
  LocalStar.LinInfo.split_injective LocalStar.LinInfo.projS_collision LocalStar.LinInfo.projL_collision
  LocalStar.LinInfo.projL_injective_arity_one
  LocalStar.RespInfo.respOf_eq_free LocalStar.RespInfo.respOf_same_fiber LocalStar.RespInfo.factorsOn_domain_iff
  LocalStar.RespInfo.subnetwork_collision LocalStar.RespInfo.vertices_not_from_response
  LocalStar.HistInfo.resp_factors_endpoint LocalStar.HistInfo.respMap_fiber LocalStar.HistInfo.center_collision
  LocalStar.HistInfo.omega_collision LocalStar.HistInfo.omega_not_descend LocalStar.HistInfo.omega_no_global_factor
  LocalStar.HistInfo.history_not_from_response LocalStar.HistInfo.complete_order_reconstruction
  LocalStar.HistInfo.complete_order_collision
  LocalStar.ZornInfo.orientation_fibers LocalStar.ZornInfo.product_fibers LocalStar.ZornInfo.product_from_parity
  LocalStar.ZornInfo.orientation_collision LocalStar.ZornInfo.product_collision LocalStar.ZornInfo.schurZ_fiber
  LocalStar.ZornInfo.descends_iff_factors LocalStar.ZornInfo.schur_collision LocalStar.ZornInfo.schur_not_descends'
  LocalStar.Task15Tests.history_control LocalStar.Task15Tests.orientation_control
  LocalStar.Task15Tests.schur_control LocalStar.Task15Tests.signed_pairs LocalStar.Task15Tests.rational_representatives

-- Task 16: prerequisites, canonicity, auxiliary data, reconstruction, canonical fractions
#local_star_require
  LocalStar.Info.sameFibers_iff_injOnImage LocalStar.Info.newLoss_not_same
  LocalStar.Info.injOnImage_of_injective LocalStar.Info.newLoss_of_collision
  LocalStar.Info.pairInjOn_iff LocalStar.Info.pairInjOn_of_coarser LocalStar.Info.pairInjOn_id
  LocalStar.WordPre.treeN_def LocalStar.WordPre.unary_eq_word LocalStar.WordPre.pathSum_unary_id
  LocalStar.WordPre.pathSum_isHom LocalStar.WordPre.pathSum_eq_lift
  LocalStar.WordPre.pathSum_universal LocalStar.WordPre.double_isHom
  LocalStar.WordPre.double_ne_pathSum LocalStar.WordPre.nonempty_generator_value
  LocalStar.WordPre.nonempty_ne_pathSum LocalStar.WordPre.nonempty_not_hom
  LocalStar.WordPre.pathSum_mapL LocalStar.WordPre.appL_eq_nil_right
  LocalStar.WordPre.isAtom_single LocalStar.WordPre.isAtom_iff LocalStar.WordPre.unit_unique
  LocalStar.WordPre.isParent_iff_atom LocalStar.WordPre.mapL_hom_invol
  LocalStar.WordPre.mapL_isAtom LocalStar.WordPre.mapL_isParent
  LocalStar.WordPre.relabel_moves_generator LocalStar.WordPre.takeT_of_le
  LocalStar.WordPre.depth_eq_of_pathSum LocalStar.WordPre.reconstruct_le
  LocalStar.WordPre.takeT_appL_rep LocalStar.WordPre.pathSum_appL_single
  LocalStar.WordPre.appL_single_ne LocalStar.WordPre.positions_insufficient
  LocalStar.WordPre.position_necessary LocalStar.WordPre.not_le_two_one
  LocalStar.WordPre.head_reconstruct_one LocalStar.WordPre.head_insufficient
  LocalStar.WordPre.rootLabel_insufficient LocalStar.WordPre.head_root_insufficient
  LocalStar.NumPre.mkZP_eq_iff_rel LocalStar.NumPre.mkZP_swap LocalStar.NumPre.repZ_add
  LocalStar.NumPre.toFrac_fiber LocalStar.NumPre.toFrac_fiber_lengths
  LocalStar.NumPre.toFrac_of_lens LocalStar.NumPre.toFrac_factors_lens
  LocalStar.NumPre.toFrac_not_injective LocalStar.NumPre.denom_tA LocalStar.NumPre.denom_tC
  LocalStar.NumPre.mk_factors_toFrac LocalStar.NumPre.toFrac_chain
  LocalStar.NumPre.canonTriple_toFrac LocalStar.NumPre.canonTriple_idem
  LocalStar.NumPre.canonTriple_eq_iff LocalStar.NumPre.ofFrac_depends_on_letters
  LocalStar.NumPre.lens_mapA LocalStar.NumPre.toFrac_mapA LocalStar.NumPre.mk_mapA
  LocalStar.NumPre.mapL_merges LocalStar.LinPre.natCast_ne_zero_iff
  LocalStar.LinPre.arity_zero_point LocalStar.LinPre.projS_inS_all
  LocalStar.LinPre.decomposition_unique_all LocalStar.LinPre.inL_inS_zero_all
  LocalStar.LinPre.projL_perm_invariant LocalStar.LinPre.projL_perm LocalStar.LinPre.projS_perm
  LocalStar.LinPre.one_ne_neg_one LocalStar.LinPre.tv_not_perm_stable LocalStar.RayPre.ray_def
  LocalStar.RayPre.prefixAt_map LocalStar.RayPre.coherent_map LocalStar.RayPre.rayOfPrefixes_map
  LocalStar.RayPre.unary_ray_unique LocalStar.RespPre.respOf_single_fiber
  LocalStar.RespPre.pair_injOn_iff_alone LocalStar.HistPre.final_omega_injective_nodup
  LocalStar.HistPre.addSel_idem LocalStar.HistPre.opSumL_single LocalStar.HistPre.omegaH_double
  LocalStar.HistPre.revisit_collision LocalStar.HistPre.final_omega_not_injective
  LocalStar.HistPre.ordResp_complete_const LocalStar.HistPre.omega_alone_complete
  LocalStar.ZornPre.ordAlt_mem LocalStar.ZornPre.ordAlt_ne LocalStar.ZornPre.histEven_ordId_ordAlt
  LocalStar.ZornPre.product_orientation_fibers LocalStar.ZornPre.orientation_from_product
  LocalStar.ZornPre.product_from_orientation LocalStar.ZornPre.product_factors_orientation
  LocalStar.ZornPre.endpoint_orientation_last_insufficient LocalStar.ZornPre.actZ_aut_iff
  LocalStar.RatNF.cons_eq_succ LocalStar.RatNF.le_zero_eq LocalStar.RatNF.findQ_spec
  LocalStar.RatNF.le_mul_pos LocalStar.RatNF.quotN_mul LocalStar.RatNF.normPair_of_normal
  LocalStar.RatNF.ofN_pos LocalStar.RatNF.ofN_neg LocalStar.RatNF.mul_ofN_mk
  LocalStar.RatNF.mul_ofN_parts LocalStar.RatNF.quotZ_mul LocalStar.RatNF.adm_iff_test
  LocalStar.RatNF.adm_congr LocalStar.RatNF.adm_den LocalStar.RatNF.firstTrue_spec
  LocalStar.RatNF.firstTrue_le LocalStar.RatNF.firstTrue_true LocalStar.RatNF.admP_den
  LocalStar.RatNF.nfDen_adm LocalStar.RatNF.nf_den LocalStar.RatNF.nf_den_pos
  LocalStar.RatNF.nf_eqv LocalStar.RatNF.admP_congr LocalStar.RatNF.nfDen_congr
  LocalStar.RatNF.eq_of_eqv_den LocalStar.RatNF.nf_sound LocalStar.RatNF.nf_eq_iff
  LocalStar.RatNF.nf_idem LocalStar.RatNF.nf_minimal LocalStar.RatNF.nf_unique
  LocalStar.RatNF.canonQ_mk LocalStar.RatNF.canonQ_injective LocalStar.RatNF.ofF_canonQ
  LocalStar.RatNF.canonQ_transfer LocalStar.Task16Tests.q1_ne_q2
  LocalStar.Task16Tests.pathSum_universal_b4 LocalStar.Task16Tests.atoms_b4
  LocalStar.Task16Tests.relabel_b4 LocalStar.Task16Tests.positions_b4
  LocalStar.Task16Tests.head_root_b4 LocalStar.Task16Tests.arity_one_reconstruct
  LocalStar.Task16Tests.toFrac_b4 LocalStar.Task16Tests.toFrac_swap_b4
  LocalStar.Task16Tests.nf_frac46 LocalStar.Task16Tests.nf_frac46_classes
  LocalStar.Task16Tests.projS_arity_zero LocalStar.Task16Tests.divisor_arity_one
  LocalStar.Task16Tests.tv_swap_b2 LocalStar.Task16Tests.projS_swap_b2
  LocalStar.Task16Tests.unary_rays LocalStar.Task16Tests.response_single_fiber_b4
  LocalStar.Task16Tests.revisit_b4 LocalStar.Task16Tests.omega_separates_b4
  LocalStar.Task16Tests.orientation_last_b4 LocalStar.Task16Tests.products_differ_b4
  LocalStar.Info.NewLoss LocalStar.Info.InjOnImage LocalStar.Info.InjOn
  LocalStar.Info.collision_coarser LocalStar.WordPre.treeNMonoid LocalStar.WordPre.double
  LocalStar.WordPre.nonemptyInd LocalStar.WordPre.IsAtom LocalStar.WordPre.takeT
  LocalStar.WordPre.positions_collision LocalStar.WordPre.rootLabel LocalStar.NumPre.lens
  LocalStar.NumPre.tA LocalStar.NumPre.tB LocalStar.NumPre.tC LocalStar.NumPre.addr_collision
  LocalStar.NumPre.toFrac_collision LocalStar.NumPre.lens_collision
  LocalStar.NumPre.frac_mk_collision LocalStar.NumPre.canonTriple LocalStar.NumPre.mapA
  LocalStar.ZornPre.ordAlt LocalStar.ZornPre.endpoint_orientation_collision LocalStar.RatNF.findQ
  LocalStar.RatNF.quotN LocalStar.RatNF.quotZ LocalStar.RatNF.Adm LocalStar.RatNF.firstTrue
  LocalStar.RatNF.admP LocalStar.RatNF.nfDen LocalStar.RatNF.nf LocalStar.RatNF.canonQ
  LocalStar.Task16Tests.frac46 LocalStar.Task16Tests.z2 LocalStar.Task16Tests.s2

-- Task 17: provenance, normal forms, alphabet domains, reconstruction, terminal sets
#local_star_require
  LocalStar.Info.pair_refines LocalStar.Info.pair_refines_right LocalStar.Info.pair_fiber_iff
  LocalStar.Info.pair_same_iff_factors LocalStar.Info.strict_of_collision
  LocalStar.Info.not_same_of_collision LocalStar.Info.pair_same_on_iff
  LocalStar.Info.sameFibers_iff_factors_both LocalStar.Info.factors_of_injective
  LocalStar.Prov.triple_ext LocalStar.Prov.addrs_injective LocalStar.Prov.forget_ofTriple
  LocalStar.Prov.source_ofTriple LocalStar.Prov.forget_eq_mk LocalStar.Prov.ofTriple_source
  LocalStar.Prov.ext_iff_source LocalStar.Prov.ofTriple_injective LocalStar.Prov.source_injective
  LocalStar.Prov.canon_eq_canonQ_forget LocalStar.Prov.canon_eq_nf
  LocalStar.Prov.provenance_diagram LocalStar.Prov.rel_of_toFrac_eq LocalStar.Prov.mk_eq_iff_rel
  LocalStar.Prov.canonQ_mk_eq_iff LocalStar.Prov.equality_ladder
  LocalStar.Prov.canon_eq_not_source_eq LocalStar.Prov.forget_fiber
  LocalStar.Prov.forget_fiber_canon LocalStar.Prov.forget_fiber_nf
  LocalStar.Prov.source_refines_forget LocalStar.Prov.forget_surjective
  LocalStar.Prov.fiberQ_forget_bijective LocalStar.Prov.forget_not_injective
  LocalStar.Prov.mk_ofFrac_canonQ LocalStar.Prov.forget_sectionQ
  LocalStar.Prov.sectionQ_not_leftInv LocalStar.Prov.canon_sectionQ
  LocalStar.Prov.canon_adds_nothing LocalStar.Prov.value_adds_nothing_to_source
  LocalStar.Prov.source_strictly_refines LocalStar.Prov.cq_eq_iff LocalStar.Prov.denom_eq_of_lens
  LocalStar.Prov.numer_eq_of_rel_denom LocalStar.Prov.cross_key LocalStar.Prov.cross_cancel
  LocalStar.Prov.len1_of_canon_23 LocalStar.Prov.len3_of_canon_12 LocalStar.Prov.len2_of_canon_13
  LocalStar.Prov.tZ_rel LocalStar.Prov.tN_rel LocalStar.Prov.len3_hyp_necessary
  LocalStar.Prov.len2_hyp_necessary LocalStar.Prov.prefixObs_of_depth_le
  LocalStar.Prov.prefixObs_injOn_depth_le LocalStar.Prov.prefixObs_eq_iff_on_depth_le
  LocalStar.Prov.canon_redundant_on_depth_le LocalStar.Prov.reconstruct_from_canon_prefix
  LocalStar.Prov.prefix_needs_value LocalStar.Prov.prefix_collision_outside
  LocalStar.Prov.prefix_needs_value_outside LocalStar.Prov.prefixObs_not_injective
  LocalStar.Prov.ne_of_depth_ne LocalStar.Prov.depth_rep LocalStar.Prov.lt_add_two
  LocalStar.Prov.prefix_insufficient LocalStar.Prov.canon_prefix_collision_depth
  LocalStar.Prov.prefix_insufficient_same_domain LocalStar.Prov.branch_canon_injOn
  LocalStar.Prov.branchT2_on LocalStar.Prov.branchT4_on LocalStar.Prov.branchT_ne
  LocalStar.Prov.branch_p2p3_not_injOn LocalStar.Prov.branch_canon_strictly_refines
  LocalStar.Prov.source_mapProv LocalStar.Prov.canon_mapProv LocalStar.Prov.forget_mapProv
  LocalStar.Prov.canon_square LocalStar.Prov.mapL_comp LocalStar.Prov.mapL_id
  LocalStar.Prov.mapA_comp LocalStar.Prov.mapA_id LocalStar.Prov.mapProv_comp
  LocalStar.Prov.mapProv_id LocalStar.Prov.mapA_injective LocalStar.Prov.mapProv_injective
  LocalStar.Prov.mk_mapA_self LocalStar.Prov.mapL_fixed_nil LocalStar.Prov.no_fixed_triple
  LocalStar.Prov.no_equivariant_map LocalStar.Prov.no_equivariant_section
  LocalStar.Prov.sections_differ LocalStar.Alph.word_empty LocalStar.Alph.triple_empty
  LocalStar.Alph.treeQ_empty LocalStar.Alph.no_field_empty LocalStar.Alph.no_twoLetters_empty
  LocalStar.Alph.unary_inhabited LocalStar.Alph.unary_canon_ne_zero
  LocalStar.Alph.word_eq_of_allEqual LocalStar.Alph.numer_ne_zero_of_allEqual
  LocalStar.Alph.realization_not_allEqual LocalStar.Alph.exists_ne_of_words
  LocalStar.Alph.realization_iff_two_letters LocalStar.Alph.ofF_letters_indep
  LocalStar.Alph.zeroQ_letters_indep LocalStar.Alph.oneQ_letters_indep
  LocalStar.Alph.addQ_letters_indep LocalStar.Alph.mulQ_letters_indep
  LocalStar.Alph.negQ_letters_indep LocalStar.Alph.invQ_letters_indep
  LocalStar.Alph.transfer_letters_indep LocalStar.RatNF.isNF_nf LocalStar.RatNF.isNF_iff_image
  LocalStar.RatNF.isNF_iff_minimal LocalStar.RatNF.isNF_unique LocalStar.RatNF.isNF_of_parts
  LocalStar.RatNF.twoTwo_not_isNF LocalStar.RatNF.nf_not_surjective LocalStar.RatNF.canonQ_isNF
  LocalStar.RatNF.canonQ_ofF LocalStar.RatNF.canonQ_ofF_isNF LocalStar.RatNF.canonQ_image
  LocalStar.RatNF.zero_isNF LocalStar.RatNF.unary_image_misses_zero LocalStar.RatNF.nf_add_compat
  LocalStar.RatNF.nf_mul_compat LocalStar.RatNF.nf_neg_compat LocalStar.RatNF.neg_neg_frac
  LocalStar.RatNF.nf_neg_comm LocalStar.RatNF.half_isNF LocalStar.RatNF.half_add_half_not_isNF
  LocalStar.RatNF.add_not_closed LocalStar.RatNF.dvdN_zero LocalStar.RatNF.dvdN_refl
  LocalStar.RatNF.quotN_zero LocalStar.RatNF.quotN_mul_of_dvd LocalStar.RatNF.absN_of_neg_zero
  LocalStar.RatNF.absN_of_pos_zero LocalStar.RatNF.dvd_parts LocalStar.RatNF.quotZ_mul_of_dvd
  LocalStar.RatNF.absN_mul_ofN LocalStar.RatNF.le_self_add_eq LocalStar.RatNF.coprime_of_isNF
  LocalStar.RatNF.nfDen_le LocalStar.RatNF.adm_sub LocalStar.RatNF.nfDen_dvd_aux
  LocalStar.RatNF.nfDen_dvd LocalStar.RatNF.isNF_of_coprime LocalStar.RatNF.isNF_iff_coprime
  LocalStar.RatNF.canonQ_coprime LocalStar.AddrRec.constOne_generator
  LocalStar.AddrRec.constOne_ne_pathSum LocalStar.AddrRec.constOne_not_hom
  LocalStar.AddrRec.word_nil_of_empty LocalStar.AddrRec.pathSum_universal_empty
  LocalStar.AddrRec.double_eq_pathSum_empty LocalStar.AddrRec.pathSum_not_surjective_empty
  LocalStar.AddrRec.head_parent_reconstruct LocalStar.AddrRec.pathSum_head_parent_injective
  LocalStar.AddrRec.parent_insufficient LocalStar.AddrRec.rootPrefix_of_le
  LocalStar.AddrRec.rootPrefix_reconstruct LocalStar.AddrRec.depth_rep'
  LocalStar.AddrRec.rootPrefix_cons_rep LocalStar.AddrRec.rootPrefix_insufficient
  LocalStar.HistObs.omega_injOn LocalStar.HistObs.weak_observables_agree
  LocalStar.HistObs.weak_family_not_injOn LocalStar.HistObs.omega_family_injOn
  LocalStar.HistObs.resp_adds_nothing LocalStar.HistObs.orientation_adds_nothing
  LocalStar.HistObs.omega_strictly_refines_orientation LocalStar.HistObs.final_numeric_const
  LocalStar.FTree.not_bnonempty_empty LocalStar.FTree.terminal_dichotomy
  LocalStar.FTree.harm_const_of_noTerminal LocalStar.FTree.harm_empty_exists
  LocalStar.FTree.harm_empty_not_unique LocalStar.FTree.harm_unique_iff
  LocalStar.FTree.lap_no_left_inverse LocalStar.Task17Tests.q1_ne_q2
  LocalStar.Task17Tests.child_zero_empty LocalStar.Task17Tests.b0_degenerate
  LocalStar.Task17Tests.b0_double LocalStar.Task17Tests.unary_controls
  LocalStar.Task17Tests.c0_ne_c1 LocalStar.Task17Tests.flip2_c0 LocalStar.Task17Tests.flip2_c1
  LocalStar.Task17Tests.flip2_free LocalStar.Task17Tests.flip2_injective
  LocalStar.Task17Tests.b2_no_equivariant_section LocalStar.Task17Tests.b2_forget_not_injective
  LocalStar.Task17Tests.b2_reconstruct LocalStar.Task17Tests.b2_prefix_only
  LocalStar.Task17Tests.b2_canon_redundant LocalStar.Task17Tests.b2_prefix_global
  LocalStar.Task17Tests.b2_prefix_insufficient LocalStar.Task17Tests.branch_refines_b1_b2
  LocalStar.Task17Tests.b2_length_witnesses LocalStar.Task17Tests.b2_letters_indep
  LocalStar.Task17Tests.b2_rootPrefix LocalStar.Task17Tests.b4_canon_not_address
  LocalStar.Task17Tests.b4_weak_history LocalStar.Task17Tests.b4_transport
  LocalStar.Task17Tests.nf_zero_ctrl LocalStar.Task17Tests.nf_neg_ctrl
  LocalStar.Task17Tests.nf_add_ctrl LocalStar.Task17Tests.nf_mul_ctrl
  LocalStar.Task17Tests.coprime_ctrl LocalStar.Task17Tests.terminal_ctrl
  LocalStar.Info.collision_of_strict LocalStar.Prov.addrs LocalStar.Prov.ProvQ
  LocalStar.Prov.ofTriple LocalStar.Prov.forget LocalStar.Prov.canon
  LocalStar.Prov.forget_collision LocalStar.Prov.sectionQ LocalStar.Prov.cq LocalStar.Prov.tZ1
  LocalStar.Prov.tZ2 LocalStar.Prov.tN1 LocalStar.Prov.tN2 LocalStar.Prov.p2p3_collision
  LocalStar.Prov.canon_lens_collision LocalStar.Prov.prefixObs LocalStar.Prov.OnBranch
  LocalStar.Prov.branchT2 LocalStar.Prov.branchT4 LocalStar.Prov.mapProv LocalStar.Alph.unaryTriple
  LocalStar.RatNF.IsNF LocalStar.RatNF.twoTwo LocalStar.RatNF.half LocalStar.RatNF.DvdN
  LocalStar.RatNF.CoprimeN LocalStar.AddrRec.constOne LocalStar.AddrRec.parentW
  LocalStar.AddrRec.rootPrefix LocalStar.AddrRec.symmetry_collision LocalStar.HistObs.lastC
  LocalStar.HistObs.weakObs LocalStar.FTree.emptyB LocalStar.FTree.HarmUnique
  LocalStar.Task17Tests.c0 LocalStar.Task17Tests.c1 LocalStar.Task17Tests.flip2
  LocalStar.Task17Tests.fr LocalStar.Task17Tests.rootTree

-- Task 19: global resistance -- every Task 19 declaration (generated by tools/gen_task19_lists.py)
#local_star_require
  LocalStar.FTree.pairB_self_only LocalStar.FTree.effR_self LocalStar.FTree.bdR_eq_effR
  LocalStar.FTree.bdR_lca LocalStar.FTree.effR_independent LocalStar.FTree.bdR_independent
  LocalStar.FTree.effR_independent_total LocalStar.FTree.pairHull_anchor
  LocalStar.FTree.mem_pairHull LocalStar.FTree.pairHull_left LocalStar.FTree.pairHull_right
  LocalStar.FTree.pairHull_root LocalStar.FTree.pairHull_ancestor LocalStar.FTree.pairHull_minimal
  LocalStar.FTree.lcaPath_walk LocalStar.FTree.lcaPath_nodup LocalStar.FTree.lcaPath_count
  LocalStar.FTree.lcaPath_sub LocalStar.FTree.nodup_walk_edges_iff
  LocalStar.FTree.nodup_walk_same_edges LocalStar.FTree.nodup_walk_self
  LocalStar.FTree.globalR_eq_bdR LocalStar.FTree.globalR_eq_effR LocalStar.FTree.globalR_lca
  LocalStar.FTree.depth_identity LocalStar.FTree.globalR_depth
  LocalStar.FTree.globalR_eq_path_length LocalStar.FTree.globalR_self
  LocalStar.FTree.globalR_nonneg LocalStar.FTree.globalR_eq_zero_iff LocalStar.FTree.globalR_symm
  LocalStar.FTree.seriesR_self LocalStar.FTree.bdR_eq_seriesR LocalStar.FTree.le_zero_add_one
  LocalStar.FTree.le_one_add_zero LocalStar.FTree.zero_le_zero_add_zero
  LocalStar.FTree.ind_xorB_triangle LocalStar.FTree.ind_sepB_triangle
  LocalStar.FTree.globalR_triangle LocalStar.FTree.globalR_ge_one
  LocalStar.FTree.eq_of_globalR_lt_one LocalStar.FTree.ball_singleton
  LocalStar.FTree.globalR_root_child LocalStar.FTree.globalR_parent_child
  LocalStar.FTree.globalR_root_chain LocalStar.FTree.one_lt_two
  LocalStar.FTree.globalR_not_ultrametric LocalStar.FTree.globalR_siblings
  LocalStar.FTree.word_arity_zero LocalStar.FTree.globalR_arity_zero LocalStar.FTree.globalR_schur
  LocalStar.FTree.gcauchy_eventually_const LocalStar.FTree.gcauchyMod_const
  LocalStar.FTree.eventuallyConst_converges LocalStar.FTree.converges_eventuallyConst
  LocalStar.FTree.gconverges_iff_eventually_const LocalStar.FTree.eventuallyConst_gcauchy
  LocalStar.FTree.gcauchy_iff_eventually_const LocalStar.FTree.gcauchy_converges
  LocalStar.FTree.gcauchyMod_converges LocalStar.FTree.gconverges_unique
  LocalStar.FTree.gcauchy_equiv_const LocalStar.FTree.const_equiv_iff
  LocalStar.FTree.globalR_prefix_succ LocalStar.FTree.prefix_not_gcauchy
  LocalStar.FTree.prefix_not_converges LocalStar.Task19Tests.d0_ne_d1
  LocalStar.Task19Tests.one_lt_four LocalStar.Task19Tests.f0_ne_f1
  LocalStar.Task19Tests.inL_pair_cases LocalStar.Task19Tests.edgeTree_left
  LocalStar.Task19Tests.edgeTree_right LocalStar.Task19Tests.c1_root_b2
  LocalStar.Task19Tests.c8_diag_b4 LocalStar.Task19Tests.c8_effR_diag_b4
  LocalStar.Task19Tests.c2_edge_b1 LocalStar.Task19Tests.c2_edge_b2
  LocalStar.Task19Tests.c2_edge_b4 LocalStar.Task19Tests.c3_chain_b1
  LocalStar.Task19Tests.c4_children_b2 LocalStar.Task19Tests.c4_children_b4
  LocalStar.Task19Tests.c5_ancestor_b4 LocalStar.Task19Tests.c6_equal_depth_b2
  LocalStar.Task19Tests.c6_depth_formula_b2 LocalStar.Task19Tests.c7_two_subtrees_b4
  LocalStar.Task19Tests.c7_value_b4 LocalStar.Task19Tests.c9_not_ultrametric_b1
  LocalStar.Task19Tests.b0_trivial LocalStar.Task19Tests.ray_b1_not_cauchy
  LocalStar.Task19Tests.const_converges_b2 LocalStar.FTree.pairHull LocalStar.FTree.lcaPath
  LocalStar.FTree.globalR LocalStar.FTree.xorB LocalStar.FTree.GCauchy LocalStar.FTree.GCauchyMod
  LocalStar.FTree.GConverges LocalStar.FTree.EventuallyConst LocalStar.FTree.GEquiv
  LocalStar.Task19Tests.u1 LocalStar.Task19Tests.d0 LocalStar.Task19Tests.d1
  LocalStar.Task19Tests.four LocalStar.Task19Tests.f0 LocalStar.Task19Tests.f1
  LocalStar.Task19Tests.edgeTree

-- Task 20: response geometry -- every Task 20 declaration (generated by tools/gen_task20_lists.py)
#local_star_require
  LocalStar.FTree.change_ref_alg LocalStar.FTree.gramG_symm LocalStar.FTree.gramG_ref_left
  LocalStar.FTree.gramG_ref_right LocalStar.FTree.gramG_diag LocalStar.FTree.two_mul_half
  LocalStar.FTree.globalR_gram LocalStar.FTree.gramG_eq_gramRef LocalStar.FTree.gramRef_independent
  LocalStar.FTree.gramG_eq_effR LocalStar.FTree.gramG_change_ref
  LocalStar.FTree.gram_same_distances LocalStar.FTree.inclPt_addr LocalStar.FTree.inclPt_injective
  LocalStar.FTree.termR_restrict LocalStar.FTree.termGram_restrict LocalStar.FTree.termR_eq_bdR
  LocalStar.FTree.termGram_eq_gramRef LocalStar.FTree.termGram_subtree_independent
  LocalStar.FTree.termR_overlap LocalStar.FTree.termGram_overlap LocalStar.FTree.bdR_overlap
  LocalStar.FTree.gramRef_overlap LocalStar.FTree.memB_refine LocalStar.FTree.bnonempty_terminals
  LocalStar.FTree.dtnMat_refine LocalStar.FTree.freeResp_refine
  LocalStar.FTree.freeResp_refine_order LocalStar.FTree.freeResp_overlap
  LocalStar.FTree.dtnMat_reduce_pair LocalStar.FTree.recover_resistance
  LocalStar.FTree.recover_resistance_tree LocalStar.FTree.recover_gram
  LocalStar.FTree.gram_schur_measured LocalStar.FTree.singleton_geometry
  LocalStar.FTree.dtnMat_no_inverse LocalStar.FTree.reference_outside_not_determined
  LocalStar.FTree.gcoord_self LocalStar.FTree.gcoord_symm LocalStar.FTree.globalR_coord
  LocalStar.FTree.polar_coord_alg LocalStar.FTree.gramG_coord_raw LocalStar.FTree.dcoord_mul
  LocalStar.FTree.gramG_coord LocalStar.FTree.globalR_coord_sum LocalStar.FTree.coord_overlap
  LocalStar.FTree.last_dec LocalStar.FTree.last_inj LocalStar.FTree.appL_snoc
  LocalStar.FTree.ecoord_split LocalStar.FTree.sumL_sumC LocalStar.FTree.ecoord_lin_indep
  LocalStar.FTree.affine_indep_general LocalStar.FTree.dcoord_lin_indep LocalStar.FTree.dcoord_span
  LocalStar.FTree.gramG_quad_eq LocalStar.FTree.dcomb_outside LocalStar.FTree.gramG_pos_def
  LocalStar.FTree.sumL_ind_carrier LocalStar.FTree.simplex_gluing
  LocalStar.FTree.metric_does_not_fix_placement LocalStar.mul4_shuffle LocalStar.inv_inv_star
  LocalStar.schur_scalar LocalStar.card_remove_ne_zero LocalStar.respP_pivot
  LocalStar.respP_pivot_ne_zero LocalStar.pivotElim_respP LocalStar.restriction_ne_schur
  LocalStar.isolated_star_simplex LocalStar.same_distances_different_operators
  LocalStar.nbr_addr_distinct LocalStar.globalR_parent_grandchild LocalStar.nbr_globalR
  LocalStar.nbr_gram LocalStar.nbr_gram_ref LocalStar.nbr_gram_pos LocalStar.ecoord_grandchild
  LocalStar.ecoord_parent_grandchild LocalStar.nbr_dcoord_indep LocalStar.K2_parent_diag
  LocalStar.K2_block_identity LocalStar.K2_left_mid_all LocalStar.K3_right_row
  LocalStar.K3_right_col LocalStar.sum_mask LocalStar.K3_left_left_eq LocalStar.K3_left_left
  LocalStar.K2_block_ne_K3 LocalStar.pext_harmonic LocalStar.pext_response
  LocalStar.nbrLabel_injective LocalStar.card_all_succ LocalStar.K3_eq_isolated
  LocalStar.child_globalR LocalStar.child_gram LocalStar.child_gram_pos LocalStar.ecoord_child
  LocalStar.child_dcoord_indep LocalStar.Task20Tests.natCast_four_ne_one
  LocalStar.Task20Tests.c1_lambda4 LocalStar.Task20Tests.c1_dtn LocalStar.Task20Tests.c2_measured
  LocalStar.Task20Tests.c2_word_root LocalStar.Task20Tests.c2_word_nonroot
  LocalStar.Task20Tests.c3_diag LocalStar.Task20Tests.c3_off LocalStar.Task20Tests.c3_ref
  LocalStar.Task20Tests.c3_measured LocalStar.Task20Tests.c4_pos
  LocalStar.Task20Tests.c4_tetrahedron_root LocalStar.Task20Tests.c4_tetrahedron_nonroot
  LocalStar.Task20Tests.c5_pivot LocalStar.Task20Tests.c5_clique LocalStar.Task20Tests.c5_isolated
  LocalStar.Task20Tests.c5_differ LocalStar.Task20Tests.c5_block_not_free
  LocalStar.Task20Tests.c5_complete LocalStar.Task20Tests.c6_root LocalStar.Task20Tests.c6_nonroot
  LocalStar.Task20Tests.c6_distinct LocalStar.Task20Tests.c7_diag LocalStar.Task20Tests.c7_off
  LocalStar.Task20Tests.c8_pos LocalStar.Task20Tests.c8_four_simplex LocalStar.Task20Tests.c9_schur
  LocalStar.Task20Tests.c9_card LocalStar.Task20Tests.c9_lambda3
  LocalStar.Task20Tests.c9_not_restriction LocalStar.Task20Tests.c10_compat
  LocalStar.Task20Tests.c10_value LocalStar.Task20Tests.c11_change
  LocalStar.Task20Tests.c11_matrices_differ LocalStar.Task20Tests.c11_same_distances
  LocalStar.Task20Tests.incl_CB LocalStar.Task20Tests.sched_iff LocalStar.Task20Tests.sched₁
  LocalStar.Task20Tests.sched₂ LocalStar.Task20Tests.c12_same_response
  LocalStar.Task20Tests.pair_sched LocalStar.Task20Tests.c12_same_resistance
  LocalStar.Task20Tests.b1_nbr_gram LocalStar.Task20Tests.b1_clique
  LocalStar.Task20Tests.b1_block_free LocalStar.Task20Tests.b2_child LocalStar.Task20Tests.b2_nbr
  LocalStar.Task20Tests.singleton_control LocalStar.Task20Tests.n1_control
  LocalStar.Task20Tests.n7_control LocalStar.FTree.gramG LocalStar.FTree.TermPt
  LocalStar.FTree.termR LocalStar.FTree.termGram LocalStar.FTree.TermIncl LocalStar.FTree.inclPt
  LocalStar.FTree.RefSchedule LocalStar.FTree.PairSchedule LocalStar.FTree.singleTerm
  LocalStar.FTree.dcoord LocalStar.FTree.dcomb LocalStar.K3 LocalStar.pext LocalStar.nbrLabel
  LocalStar.Task20Tests.three LocalStar.Task20Tests.four LocalStar.Task20Tests.h0
  LocalStar.Task20Tests.h1 LocalStar.Task20Tests.h2 LocalStar.Task20Tests.h3
  LocalStar.Task20Tests.u1 LocalStar.Task20Tests.d0 LocalStar.Task20Tests.d1
  LocalStar.Task20Tests.allSel LocalStar.Task20Tests.leavesOnly LocalStar.Task20Tests.hullThree
  LocalStar.Task20Tests.termB LocalStar.Task20Tests.termC

-- Task 21: two-star response = canonical free response -- every Task 21 declaration (generated by tools/gen_task21_lists.py)
#local_star_require
  LocalStar.nbr_head_not_mem LocalStar.mem_nbrTerminals LocalStar.nbrTerminals_nodup
  LocalStar.nbrTerminals_nonempty LocalStar.uembed_mem_nbrTerminals LocalStar.mid_not_terminal
  LocalStar.nbrTerminals_sub_twoStar LocalStar.actT_twoStar LocalStar.pt_uembed
  LocalStar.pt_mid_mid LocalStar.pt_right_right LocalStar.pt_uv_ne LocalStar.sumU_pt
  LocalStar.liftU_uembed LocalStar.nbrExt_harmonic LocalStar.nbrExt_nbr LocalStar.twoStar_harm
  LocalStar.twoStar_nbr_bnonempty LocalStar.K3_sift LocalStar.twoStar_dtn_nbr
  LocalStar.K3_eq_freeResp LocalStar.K3_mid_row LocalStar.K3_symm LocalStar.K3_mid_col
  LocalStar.K3_eq_freeResp_all LocalStar.twoStar_two_paths LocalStar.freeResp_nbr_address_indep
  LocalStar.freeResp_nbr_isolated LocalStar.freeResp_nbr_parent_diag LocalStar.freeResp_nbr_offdiag
  LocalStar.freeResp_nbr_resistance LocalStar.freeResp_nbr_gram LocalStar.freeResp_nbr_affine_indep
  LocalStar.chainW_injective LocalStar.chainL_desc LocalStar.chainL_nodup LocalStar.chainL_head_mem
  LocalStar.mem_chainL LocalStar.chainL_root_mem LocalStar.chain_dcoord_indep
  LocalStar.Task21Tests.natCast_four_ne_one LocalStar.Task21Tests.freeResp_child_diag
  LocalStar.Task21Tests.t1_eq LocalStar.Task21Tests.t1_parent_diag
  LocalStar.Task21Tests.t1_parent_child LocalStar.Task21Tests.t1_block_free
  LocalStar.Task21Tests.t2_eq LocalStar.Task21Tests.t2_offdiag LocalStar.Task21Tests.t2_child_diag
  LocalStar.Task21Tests.t3_root_eq LocalStar.Task21Tests.t3_offdiag
  LocalStar.Task21Tests.t3_nonroot_eq LocalStar.Task21Tests.t3_parent_child
  LocalStar.Task21Tests.t3_parent_diag LocalStar.Task21Tests.t3_child_diag
  LocalStar.Task21Tests.t3_address_indep LocalStar.Task21Tests.t11_K2_ne_freeResp
  LocalStar.Task21Tests.t3_affine_dim LocalStar.Task21Tests.t12_shared
  LocalStar.Task21Tests.t12_pendant LocalStar.Task21Tests.t12_members
  LocalStar.Task21Tests.t12_shared_row_zero LocalStar.Task21Tests.t12_pendant_col_zero
  LocalStar.Task21Tests.chain_four LocalStar.nbrTerminals LocalStar.liftU LocalStar.nbrExt
  LocalStar.chainW LocalStar.chainL LocalStar.Task21Tests.three LocalStar.Task21Tests.four
  LocalStar.Task21Tests.h0 LocalStar.Task21Tests.h1 LocalStar.Task21Tests.h2
  LocalStar.Task21Tests.h3 LocalStar.Task21Tests.u1 LocalStar.Task21Tests.d0
  LocalStar.Task21Tests.d1

-- Task 22: global simplicial structure of the effective response geometry -- every Task 22 declaration (generated by tools/gen_task22_lists.py)
#local_star_require
  LocalStar.SComplex.not_mem_emptyFace LocalStar.SComplex.mem_vertexFace
  LocalStar.SComplex.mem_ofList LocalStar.SComplex.mem_subFace LocalStar.SComplex.mem_union
  LocalStar.SComplex.mem_inter LocalStar.SComplex.isFaceSet_iff_finite
  LocalStar.SComplex.empty_isFace LocalStar.SComplex.singleton_isFace
  LocalStar.SComplex.nodup_list_face LocalStar.SComplex.list_isFace
  LocalStar.SComplex.subset_isFace LocalStar.SComplex.union_isFace LocalStar.SComplex.inter_isFace
  LocalStar.SComplex.faceIncl_refl LocalStar.SComplex.faceIncl_trans
  LocalStar.SComplex.faceIncl_antisymm LocalStar.SComplex.faceEq_iff_incl
  LocalStar.SComplex.faceEq_refl LocalStar.SComplex.faceEq_symm LocalStar.SComplex.faceEq_trans
  LocalStar.SComplex.ofList_perm LocalStar.SComplex.ofList_self LocalStar.SComplex.emptyFace_incl
  LocalStar.SComplex.vertexFace_incl LocalStar.SComplex.subFace_incl
  LocalStar.SComplex.union_incl_left LocalStar.SComplex.union_incl_right
  LocalStar.SComplex.union_least LocalStar.SComplex.inter_incl_left
  LocalStar.SComplex.inter_incl_right LocalStar.SComplex.inter_greatest
  LocalStar.SComplex.union_congr LocalStar.SComplex.inter_congr LocalStar.SComplex.ofTerm_nonempty
  LocalStar.SComplex.toTerm_ofTerm LocalStar.SComplex.ofTerm_toTerm LocalStar.SComplex.mem_toTerm
  LocalStar.SComplex.nonempty_iff_terminals LocalStar.SComplex.faceEq_nonempty
  LocalStar.SComplex.emptyFace_not_nonempty LocalStar.SComplex.vertexFace_nonempty
  LocalStar.SComplex.freeResp_enum_indep LocalStar.SComplex.faceResp_enum_indep
  LocalStar.SComplex.refSchedule_exists LocalStar.SComplex.faceResp_schur
  LocalStar.SComplex.faceResp_schur_canonical LocalStar.SComplex.faceResp_overlap
  LocalStar.SComplex.face_termR_enum_indep LocalStar.SComplex.pairSchedule_exists
  LocalStar.SComplex.face_recover_resistance LocalStar.SComplex.face_recover_gram
  LocalStar.SComplex.face_termR_restrict LocalStar.SComplex.face_termR_overlap
  LocalStar.SComplex.face_termGram_overlap LocalStar.SComplex.face_change_ref
  LocalStar.SComplex.xcoord_fn LocalStar.SComplex.xcoord_carrier_indep
  LocalStar.SComplex.xcoord_dist LocalStar.SComplex.xcoord_gram
  LocalStar.SComplex.face_affine_indep LocalStar.SComplex.faceCoord_restrict
  LocalStar.SComplex.faceCoord_overlap LocalStar.SComplex.wsum_witness
  LocalStar.SComplex.wsum_witness2 LocalStar.SComplex.total_witness LocalStar.SComplex.total_eqv
  LocalStar.SComplex.common_witness LocalStar.SComplex.BaryPt.Eqv.refl
  LocalStar.SComplex.BaryPt.Eqv.symm LocalStar.SComplex.BaryPt.Eqv.trans
  LocalStar.SComplex.total_on_face LocalStar.SComplex.baryPt_nonneg
  LocalStar.SComplex.not_suppOn_empty LocalStar.SComplex.suppOn_nonempty
  LocalStar.SComplex.suppOn_congr LocalStar.SComplex.suppOn_mono LocalStar.SComplex.suppOn_eqv
  LocalStar.SComplex.vertexPt_suppOn LocalStar.SComplex.face_has_point
  LocalStar.SComplex.term_vanish LocalStar.SComplex.realize_witness LocalStar.SComplex.realize_eqv
  LocalStar.SComplex.realize_vertex LocalStar.SComplex.realize_on_face
  LocalStar.SComplex.realize_injective LocalStar.SComplex.realize_eq_iff
  LocalStar.SComplex.realization_empty LocalStar.SComplex.realization_mono
  LocalStar.SComplex.common_point_inter LocalStar.SComplex.realization_inter
  LocalStar.SComplex.realization_disjoint LocalStar.SComplex.nzB_iff
  LocalStar.SComplex.mem_suppPlus LocalStar.SComplex.suppOn_suppPlus
  LocalStar.SComplex.suppPlus_nonempty LocalStar.SComplex.suppPlus_incl
  LocalStar.SComplex.minFace_exists LocalStar.SComplex.minFace_unique
  LocalStar.SComplex.isMinFace_iff LocalStar.SComplex.suppPlus_eqv
  LocalStar.SComplex.suppPlus_of_realize LocalStar.SComplex.relInt_suppPlus
  LocalStar.SComplex.relInt_eq_suppPlus LocalStar.SComplex.relInt_disjoint
  LocalStar.SComplex.relInt_cover LocalStar.SComplex.mem_dropV LocalStar.SComplex.nodup_dropV
  LocalStar.SComplex.filterL_cons_true LocalStar.SComplex.filterL_cons_false
  LocalStar.SComplex.filterL_all LocalStar.SComplex.countL_drop LocalStar.SComplex.dcoord_self
  LocalStar.SComplex.face_affine_dim LocalStar.SComplex.face_dim_ref_indep
  LocalStar.SComplex.word_zero LocalStar.SComplex.face_zero_cases LocalStar.SComplex.baryPt_zero
  LocalStar.SComplex.realization_zero LocalStar.SComplex.face_zero_count
  LocalStar.SComplex.root_maximal_zero LocalStar.SComplex.depth_chainW
  LocalStar.SComplex.countL_chainL LocalStar.SComplex.chain_face_dim
  LocalStar.SComplex.no_dim_bound LocalStar.SComplex.freshVertex_not_mem
  LocalStar.SComplex.extendFace_strict LocalStar.SComplex.no_maximal_face
  LocalStar.SComplex.no_maximal_face_of_pos LocalStar.SComplex.mem_mapFace
  LocalStar.SComplex.mapFace_incl LocalStar.SComplex.mapFace_incl_iff LocalStar.SComplex.swapW_left
  LocalStar.SComplex.swapW_right LocalStar.SComplex.swapW_other LocalStar.SComplex.swapW_invol
  LocalStar.SComplex.one_add_one_ne_one LocalStar.SComplex.incidence_not_recover
  LocalStar.Task22Tests.half_add_half LocalStar.Task22Tests.zero_lt_two
  LocalStar.Task22Tests.half_pos LocalStar.Task22Tests.midFn_off LocalStar.Task22Tests.midFn_nonneg
  LocalStar.Task22Tests.midFn_left LocalStar.Task22Tests.midFn_right
  LocalStar.Task22Tests.pair_nodup LocalStar.Task22Tests.midPt_relInt
  LocalStar.Task22Tests.midPt_minFace LocalStar.Task22Tests.midPt_ne_vertex
  LocalStar.Task22Tests.z1 LocalStar.Task22Tests.z2 LocalStar.Task22Tests.z3
  LocalStar.Task22Tests.z4 LocalStar.Task22Tests.z5 LocalStar.Task22Tests.root_ne_child
  LocalStar.Task22Tests.child_ne_grand LocalStar.Task22Tests.o1_inter
  LocalStar.Task22Tests.o1_mid_coord LocalStar.Task22Tests.o1_unbounded
  LocalStar.Task22Tests.o1_no_max LocalStar.Task22Tests.o1_chain_dim_three
  LocalStar.Task22Tests.o1_not_recover LocalStar.Task22Tests.d0_ne_d1
  LocalStar.Task22Tests.t2_disjoint LocalStar.Task22Tests.t2_nonroot_mid
  LocalStar.Task22Tests.t2_midpoint_not_vertex LocalStar.Task22Tests.f1_chain_dim_four
  LocalStar.Task22Tests.f2_no_max LocalStar.Task22Tests.f3_singleton_dim
  LocalStar.Task22Tests.f4_face_resp LocalStar.Task22Tests.f5_resistance
  LocalStar.Task22Tests.f6_empty LocalStar.SComplex.SimplicialFace LocalStar.SComplex.vertices
  LocalStar.SComplex.FaceIncl LocalStar.SComplex.FaceEq LocalStar.SComplex.FaceNonempty
  LocalStar.SComplex.IsFaceSet LocalStar.SComplex.FiniteSet LocalStar.SComplex.emptyFace
  LocalStar.SComplex.vertexFace LocalStar.SComplex.ofList LocalStar.SComplex.subFace
  LocalStar.SComplex.union LocalStar.SComplex.inter LocalStar.SComplex.toTerm
  LocalStar.SComplex.ofTerm LocalStar.SComplex.faceResp LocalStar.SComplex.refList
  LocalStar.SComplex.pairList LocalStar.SComplex.xcoord LocalStar.SComplex.faceCoord
  LocalStar.SComplex.wsum LocalStar.SComplex.total LocalStar.SComplex.BaryPt
  LocalStar.SComplex.BaryPt.Eqv LocalStar.SComplex.SuppOn LocalStar.SComplex.vertexPt
  LocalStar.SComplex.realize LocalStar.SComplex.realizePot LocalStar.SComplex.Realization
  LocalStar.SComplex.nzB LocalStar.SComplex.suppPlus LocalStar.SComplex.IsMinFace
  LocalStar.SComplex.RelInt LocalStar.SComplex.dropV LocalStar.SComplex.IsMaximal
  LocalStar.SComplex.chainFace LocalStar.SComplex.freshVertex LocalStar.SComplex.extendFace
  LocalStar.SComplex.mapFace LocalStar.SComplex.swapW LocalStar.Task22Tests.three
  LocalStar.Task22Tests.four LocalStar.Task22Tests.u1 LocalStar.Task22Tests.d0
  LocalStar.Task22Tests.d1 LocalStar.Task22Tests.h0 LocalStar.Task22Tests.h1
  LocalStar.Task22Tests.midFn LocalStar.Task22Tests.midPt LocalStar.Task22Tests.pairFace

-- Task 23: algebraic origin and local-to-global compatibility -- every Task 23 declaration (generated by tools/gen_task23_lists.py)
#local_star_require
  LocalStar.Coherence.faceIncl_trans LocalStar.Coherence.faceIncl_refl
  LocalStar.Coherence.reduce_id LocalStar.Coherence.schurSeq_append
  LocalStar.Coherence.reduce_coherent LocalStar.Coherence.reduce_coherent_sched
  LocalStar.Coherence.reduce_stepwise_concat LocalStar.Coherence.union_nonempty
  LocalStar.Coherence.overlap_diagram LocalStar.Coherence.overlap_general
  LocalStar.Coherence.faceResp_tree_indep LocalStar.Coherence.schurStep_homogeneous
  LocalStar.Coherence.schurStep_zero_scalar LocalStar.Coherence.unitAt_vv
  LocalStar.Coherence.unitAt_left LocalStar.Coherence.unitAt_right
  LocalStar.Coherence.inv_two_ne_one LocalStar.Coherence.schurStep_not_additive
  LocalStar.Coherence.schurStep_not_additive_child LocalStar.Coherence.schurStep_id
  LocalStar.Origin.factors_trans LocalStar.Origin.collision_blocks_coarser_source
  LocalStar.Origin.common_source_finer LocalStar.Origin.static_source_no_omega
  LocalStar.Origin.history_source_finer LocalStar.Origin.pair_source_recovers
  LocalStar.Origin.length_source_no_address LocalStar.Origin.integer_source_no_pair
  LocalStar.Origin.assoc_of_faithful_mul LocalStar.Origin.zorn_no_faithful_assoc
  LocalStar.Origin.zorn_assoc_collision LocalStar.Origin.zorn_injectivity_needed
  LocalStar.Origin.zorn_associativity_needed LocalStar.Origin.opMul_assoc
  LocalStar.Origin.zorn_no_faithful_op_rep LocalStar.Origin.schurZ_no_induced_product
  LocalStar.Origin.schurZ_product_not_factors LocalStar.Task23Tests.pair_nodup
  LocalStar.Task23Tests.triple_nodup LocalStar.Task23Tests.test_nonadditive_b1
  LocalStar.Task23Tests.r1 LocalStar.Task23Tests.r11 LocalStar.Task23Tests.r1_11
  LocalStar.Task23Tests.test_coherent_b1 LocalStar.Task23Tests.r2a LocalStar.Task23Tests.r2b
  LocalStar.Task23Tests.test_overlap_b2 LocalStar.Task23Tests.test_history_b2
  LocalStar.Task23Tests.test_address_b2 LocalStar.Task23Tests.r4a LocalStar.Task23Tests.r4b
  LocalStar.Task23Tests.r4ab LocalStar.Task23Tests.test_coherent_b4
  LocalStar.Task23Tests.test_zorn_unit_not_injective LocalStar.Task23Tests.test_zorn_op_b2
  LocalStar.Task23Tests.test_schurZ LocalStar.Coherence.faceReduce LocalStar.Coherence.addW
  LocalStar.Coherence.smulW LocalStar.Coherence.unitAt LocalStar.Coherence.onesW
  LocalStar.Coherence.idW LocalStar.Task23Tests.three LocalStar.Task23Tests.four
  LocalStar.Task23Tests.u1 LocalStar.Task23Tests.d0 LocalStar.Task23Tests.d1
  LocalStar.Task23Tests.h0 LocalStar.Task23Tests.h1 LocalStar.Task23Tests.single
  LocalStar.Task23Tests.pairF LocalStar.Task23Tests.tripleF

-- Task 24: infinite-carrier operator algebra and bottom-up reconstruction -- every Task 24 declaration (generated by tools/gen_task24_lists.py)
#local_star_require
  LocalStar.GlobalOp.pot_add_congr LocalStar.GlobalOp.pot_smul_congr
  LocalStar.GlobalOp.pot_neg_congr LocalStar.GlobalOp.pot_add_comm LocalStar.GlobalOp.pot_add_assoc
  LocalStar.GlobalOp.pot_zero_add LocalStar.GlobalOp.pot_add_neg LocalStar.GlobalOp.pot_one_smul
  LocalStar.GlobalOp.pot_smul_smul LocalStar.GlobalOp.pot_smul_add LocalStar.GlobalOp.pot_add_smul
  LocalStar.GlobalOp.pot_zero_smul LocalStar.GlobalOp.pot_smul_zero
  LocalStar.GlobalOp.pointPot_self LocalStar.GlobalOp.pointPot_ne
  LocalStar.GlobalOp.pointPot_unique LocalStar.GlobalOp.pointPot_injective
  LocalStar.GlobalOp.lincomb_fn LocalStar.GlobalOp.lincomb_fn_nodup LocalStar.GlobalOp.mem_dedupW
  LocalStar.GlobalOp.nodup_dedupW LocalStar.GlobalOp.expand_eqv LocalStar.GlobalOp.lincomb_indep
  LocalStar.GlobalOp.rayList_depth LocalStar.GlobalOp.rayList_nodup LocalStar.GlobalOp.rayList_mem
  LocalStar.GlobalOp.deep_address LocalStar.GlobalOp.rayW_injective
  LocalStar.GlobalOp.ray_family_indep LocalStar.GlobalOp.no_finite_carrier
  LocalStar.GlobalOp.arity_zero_word LocalStar.GlobalOp.arity_zero_expand
  LocalStar.GlobalOp.GEnd.Eqv.refl LocalStar.GlobalOp.GEnd.Eqv.symm
  LocalStar.GlobalOp.GEnd.Eqv.trans LocalStar.GlobalOp.GEnd.gsum_fn
  LocalStar.GlobalOp.GEnd.app_congr LocalStar.GlobalOp.GEnd.add_congr
  LocalStar.GlobalOp.GEnd.smul_congr LocalStar.GlobalOp.GEnd.neg_congr
  LocalStar.GlobalOp.GEnd.comp_congr LocalStar.GlobalOp.GEnd.comm_congr
  LocalStar.GlobalOp.GEnd.map_zero LocalStar.GlobalOp.GEnd.map_neg
  LocalStar.GlobalOp.GEnd.add_comm' LocalStar.GlobalOp.GEnd.add_assoc'
  LocalStar.GlobalOp.GEnd.zero_add' LocalStar.GlobalOp.GEnd.add_zero'
  LocalStar.GlobalOp.GEnd.add_neg' LocalStar.GlobalOp.GEnd.one_smul'
  LocalStar.GlobalOp.GEnd.smul_smul' LocalStar.GlobalOp.GEnd.smul_add'
  LocalStar.GlobalOp.GEnd.add_smul' LocalStar.GlobalOp.GEnd.zero_smul'
  LocalStar.GlobalOp.GEnd.comp_assoc LocalStar.GlobalOp.GEnd.id_comp
  LocalStar.GlobalOp.GEnd.comp_id LocalStar.GlobalOp.GEnd.comp_assoc_eqv
  LocalStar.GlobalOp.GEnd.comp_add LocalStar.GlobalOp.GEnd.add_comp
  LocalStar.GlobalOp.GEnd.comp_smul LocalStar.GlobalOp.GEnd.smul_comp
  LocalStar.GlobalOp.GEnd.comp_zero LocalStar.GlobalOp.GEnd.zero_comp
  LocalStar.GlobalOp.GEnd.comp_neg LocalStar.GlobalOp.GEnd.neg_comp
  LocalStar.GlobalOp.GEnd.comp_sub LocalStar.GlobalOp.GEnd.sub_comp
  LocalStar.GlobalOp.GEnd.comm_antisymm LocalStar.GlobalOp.GEnd.comm_self
  LocalStar.GlobalOp.GEnd.gsum_congr LocalStar.GlobalOp.GEnd.comp_gsum
  LocalStar.GlobalOp.GEnd.gsum_comp LocalStar.GlobalOp.GEnd.scalar_injective
  LocalStar.GlobalOp.GEnd.ent_col_finite LocalStar.GlobalOp.GEnd.app_lincomb
  LocalStar.GlobalOp.GEnd.app_matrix LocalStar.GlobalOp.GEnd.ext_point
  LocalStar.GlobalOp.GEnd.eqv_iff_ent LocalStar.GlobalOp.GEnd.arity_zero_scalar
  LocalStar.GlobalOp.GEnd.arity_zero_comm LocalStar.GlobalOp.stripPre_appL
  LocalStar.GlobalOp.eq_of_stripPre LocalStar.GlobalOp.stripPre_appL_bind
  LocalStar.GlobalOp.shiftFn_appL LocalStar.GlobalOp.shiftFn_none LocalStar.GlobalOp.shiftFn_some
  LocalStar.GlobalOp.shiftWord_fn LocalStar.GlobalOp.shiftWord_point
  LocalStar.GlobalOp.shiftGen_point LocalStar.GlobalOp.shiftWord_nil
  LocalStar.GlobalOp.shiftWord_appL LocalStar.GlobalOp.shiftWord_root
  LocalStar.GlobalOp.shiftWord_injective LocalStar.GlobalOp.shiftWord_separates
  LocalStar.GlobalOp.word_action_faithful LocalStar.GlobalOp.shiftGen_comp
  LocalStar.GlobalOp.shift_deep LocalStar.GlobalOp.shift_comm_iff
  LocalStar.GlobalOp.shiftGen_noncomm LocalStar.GlobalOp.arity_one_shift_comm
  LocalStar.GlobalOp.shiftWord_cons LocalStar.GlobalOp.arity_zero_shift
  LocalStar.GlobalOp.shiftComb_root LocalStar.GlobalOp.shiftComb_indep
  LocalStar.GlobalOp.shiftComb_comp LocalStar.GlobalOp.embed_mem_starList
  LocalStar.GlobalOp.mem_starList LocalStar.GlobalOp.off_of_not_mem LocalStar.GlobalOp.pt_embed
  LocalStar.GlobalOp.sumV_pt_embed LocalStar.GlobalOp.sumV_mul_pt_embed
  LocalStar.GlobalOp.embFn_embed LocalStar.GlobalOp.embFn_off LocalStar.GlobalOp.embFn_congr
  LocalStar.GlobalOp.embFn_add LocalStar.GlobalOp.embFn_smul LocalStar.GlobalOp.embStar_fn
  LocalStar.GlobalOp.embStar_off_input LocalStar.GlobalOp.embStar_entry
  LocalStar.GlobalOp.embStar_entry_off LocalStar.GlobalOp.embStar_injective
  LocalStar.GlobalOp.embStar_add LocalStar.GlobalOp.embStar_smul LocalStar.GlobalOp.embStar_neg
  LocalStar.GlobalOp.opMul_sum LocalStar.GlobalOp.embStar_mul LocalStar.GlobalOp.embStar_comm
  LocalStar.GlobalOp.emb_zero_iff LocalStar.GlobalOp.emb_comm_zero_iff
  LocalStar.GlobalOp.opMul_one_left LocalStar.GlobalOp.opMul_one_right LocalStar.GlobalOp.projS_fn
  LocalStar.GlobalOp.projS_idem LocalStar.GlobalOp.embStar_one
  LocalStar.GlobalOp.grandchild_not_mem LocalStar.GlobalOp.embStar_one_not_id
  LocalStar.GlobalOp.arity_zero_embStar_one LocalStar.GlobalOp.embStar_disjoint
  LocalStar.GlobalOp.sibling_stars_disjoint LocalStar.GlobalOp.sibling_comm_zero
  LocalStar.GlobalOp.parent_off_child_star LocalStar.GlobalOp.sibling_off_child_star
  LocalStar.GlobalOp.parent_child_comm_entry LocalStar.GlobalOp.parent_child_comm_ne
  LocalStar.GlobalOp.matExt_fn LocalStar.GlobalOp.matExt_add LocalStar.GlobalOp.matExt_smul
  LocalStar.GlobalOp.matExt_mul LocalStar.GlobalOp.matExt_entry LocalStar.GlobalOp.matExt_injective
  LocalStar.GlobalOp.matExt_enlarge LocalStar.GlobalOp.direct_system_mul
  LocalStar.GlobalOp.direct_system_add LocalStar.GlobalOp.matExt_one LocalStar.GlobalOp.id_split
  LocalStar.GlobalOp.compress_add LocalStar.GlobalOp.compress_matExt
  LocalStar.GlobalOp.compress_defect LocalStar.GlobalOp.embFn_unit
  LocalStar.GlobalOp.compress_not_mul LocalStar.GlobalOp.not_mem_nbhd_self
  LocalStar.GlobalOp.not_mem_nbhd_child LocalStar.GlobalOp.not_mem_nbhd_parent
  LocalStar.GlobalOp.infLap_vanish LocalStar.GlobalOp.lin_sub LocalStar.GlobalOp.smul_sub'
  LocalStar.GlobalOp.infLap_add LocalStar.GlobalOp.infLap_smul LocalStar.GlobalOp.infLap_congr
  LocalStar.GlobalOp.lapOp_fn LocalStar.GlobalOp.lap_eq_actT LocalStar.GlobalOp.support_not_enough
  LocalStar.GlobalOp.pair0_lap LocalStar.GlobalOp.matExt_lapT_act LocalStar.GlobalOp.lap_eq_matExt
  LocalStar.GlobalOp.lapT_global_assembly LocalStar.GlobalOp.starT_out_left
  LocalStar.GlobalOp.starT_out_right LocalStar.GlobalOp.ent_embStar LocalStar.GlobalOp.ent_matExt
  LocalStar.GlobalOp.star_bridge LocalStar.GlobalOp.lapT_embStar_assembly
  LocalStar.GlobalOp.id_not_finite_support LocalStar.GlobalOp.arity_zero_id_finite
  LocalStar.GlobalOp.lap_not_finite_support LocalStar.GlobalOp.matExt_congr
  LocalStar.GlobalOp.respG_fn LocalStar.GlobalOp.respG_entry LocalStar.GlobalOp.respG_reduce
  LocalStar.GlobalOp.respG_coherent LocalStar.GlobalOp.respG_overlap
  LocalStar.GlobalOp.schur_not_global_additive LocalStar.GlobalOp.schur_ne_compress
  LocalStar.GlobalOp.zorn_no_faithful_global_literal LocalStar.GlobalOp.zorn_no_faithful_global
  LocalStar.GlobalOp.zorn_global_collision LocalStar.GlobalOp.prodL_gen
  LocalStar.GlobalOp.generator_history_recovered LocalStar.GlobalOp.history_order_retained
  LocalStar.GlobalOp.product_forgets_segmentation
  LocalStar.GlobalOp.static_response_history_obstruction LocalStar.GlobalOp.mapL_fb
  LocalStar.GlobalOp.mapL_bf LocalStar.GlobalOp.relab_point LocalStar.GlobalOp.relab_shift
  LocalStar.GlobalOp.proj_not_shift_comb LocalStar.Task24Tests.d01 LocalStar.Task24Tests.h01
  LocalStar.Task24Tests.test_b0_scalar LocalStar.Task24Tests.test_b0_comm
  LocalStar.Task24Tests.test_b0_shift LocalStar.Task24Tests.test_b0_unital
  LocalStar.Task24Tests.test_b0_id_finite LocalStar.Task24Tests.test_b1_indep
  LocalStar.Task24Tests.test_b1_comm LocalStar.Task24Tests.test_b1_not_unital
  LocalStar.Task24Tests.test_b1_parent_child_root
  LocalStar.Task24Tests.test_b1_parent_child_nonroot LocalStar.Task24Tests.test_b1_compress
  LocalStar.Task24Tests.test_b2_noncomm LocalStar.Task24Tests.test_b2_not_all_comm
  LocalStar.Task24Tests.test_b2_sibling_comm LocalStar.Task24Tests.test_b2_history
  LocalStar.Task24Tests.test_b2_word_faithful LocalStar.Task24Tests.test_b4_noncomm
  LocalStar.Task24Tests.test_b4_shift_point LocalStar.Task24Tests.test_b4_parent_child_entry
  LocalStar.Task24Tests.test_b4_lap_not_finite LocalStar.Task24Tests.test_b4_id_not_finite
  LocalStar.Task24Tests.test_b4_support_not_enough LocalStar.Task24Tests.test_b4_lap_compat
  LocalStar.Task24Tests.test_b4_energy LocalStar.Task24Tests.test_b4_zorn
  LocalStar.Task24Tests.test_matExt_empty LocalStar.Task24Tests.test_matExt_one
  LocalStar.Task24Tests.test_b4_assembly LocalStar.GlobalOp.pointPot LocalStar.GlobalOp.lincomb
  LocalStar.GlobalOp.dedupW LocalStar.GlobalOp.expand LocalStar.GlobalOp.rayList
  LocalStar.GlobalOp.GEnd LocalStar.GlobalOp.GEnd.Eqv LocalStar.GlobalOp.GEnd.zero
  LocalStar.GlobalOp.GEnd.id LocalStar.GlobalOp.GEnd.add LocalStar.GlobalOp.GEnd.smul
  LocalStar.GlobalOp.GEnd.neg LocalStar.GlobalOp.GEnd.comp LocalStar.GlobalOp.GEnd.sub
  LocalStar.GlobalOp.GEnd.comm LocalStar.GlobalOp.GEnd.gsum LocalStar.GlobalOp.GEnd.scalar
  LocalStar.GlobalOp.GEnd.ent LocalStar.GlobalOp.stripPre LocalStar.GlobalOp.shiftFn
  LocalStar.GlobalOp.shiftPot LocalStar.GlobalOp.shiftWord LocalStar.GlobalOp.shiftGen
  LocalStar.GlobalOp.shiftComb LocalStar.GlobalOp.starList LocalStar.GlobalOp.embFn
  LocalStar.GlobalOp.embStar LocalStar.GlobalOp.opAddL LocalStar.GlobalOp.opSmulL
  LocalStar.GlobalOp.opNegL LocalStar.GlobalOp.opOne LocalStar.GlobalOp.projS
  LocalStar.GlobalOp.matExt LocalStar.GlobalOp.matMulL LocalStar.GlobalOp.restr
  LocalStar.GlobalOp.idM LocalStar.GlobalOp.compress LocalStar.GlobalOp.coproj
  LocalStar.GlobalOp.unitM LocalStar.GlobalOp.parentL LocalStar.GlobalOp.nbhd
  LocalStar.GlobalOp.nbhdList LocalStar.GlobalOp.lapOp LocalStar.GlobalOp.respG
  LocalStar.GlobalOp.histProd LocalStar.GlobalOp.relab LocalStar.Task24Tests.three
  LocalStar.Task24Tests.four LocalStar.Task24Tests.u1 LocalStar.Task24Tests.d0
  LocalStar.Task24Tests.d1 LocalStar.Task24Tests.h0 LocalStar.Task24Tests.h1

-- Task 25: intrinsic algebraic generation and reconstruction -- every Task 25 declaration (generated by tools/gen_task25_lists.py)
#local_star_require
  LocalStar.GlobalOp.inL_stripList LocalStar.GlobalOp.backWord_fn LocalStar.GlobalOp.backGen_fn
  LocalStar.GlobalOp.backWord_point_appL LocalStar.GlobalOp.backWord_point_none
  LocalStar.GlobalOp.backGen_point_self LocalStar.GlobalOp.backGen_point_ne
  LocalStar.GlobalOp.backGen_point_root LocalStar.GlobalOp.backWord_nil
  LocalStar.GlobalOp.backWord_appL LocalStar.GlobalOp.backWord_cons LocalStar.GlobalOp.back_shift
  LocalStar.GlobalOp.back_shift_gen_self LocalStar.GlobalOp.back_shift_gen_ne
  LocalStar.GlobalOp.back_shift_ext LocalStar.GlobalOp.back_shift_ret
  LocalStar.GlobalOp.back_shift_incomp LocalStar.GlobalOp.gen_incomp
  LocalStar.GlobalOp.prefProj_appL LocalStar.GlobalOp.prefProj_none
  LocalStar.GlobalOp.prefProj_supported LocalStar.GlobalOp.prefProj_fix
  LocalStar.GlobalOp.prefProj_idem LocalStar.GlobalOp.prefProj_point_appL
  LocalStar.GlobalOp.prefProj_point_none LocalStar.GlobalOp.prefProj_orth
  LocalStar.GlobalOp.prefProj_gen_orth LocalStar.GlobalOp.prefProj_shift
  LocalStar.GlobalOp.back_prefProj LocalStar.GlobalOp.prefProj_shift_ne
  LocalStar.GlobalOp.backWord_ent_transpose LocalStar.GlobalOp.pt_root_cons
  LocalStar.GlobalOp.appL_cons_ne_self LocalStar.GlobalOp.shiftGen_root
  LocalStar.GlobalOp.prefProj_gen_cons LocalStar.GlobalOp.prefSum_root
  LocalStar.GlobalOp.prefSum_cons LocalStar.GlobalOp.rootProj_fn
  LocalStar.GlobalOp.rootProj_point_root LocalStar.GlobalOp.rootProj_point_ne
  LocalStar.GlobalOp.ind_memB_root LocalStar.GlobalOp.rootProj_eq_projS
  LocalStar.GlobalOp.rootProj_idem LocalStar.GlobalOp.rootProj_ne_zero
  LocalStar.GlobalOp.back_rootProj LocalStar.GlobalOp.rootProj_shift LocalStar.GlobalOp.matUnit_fn
  LocalStar.GlobalOp.matUnit_point_self LocalStar.GlobalOp.matUnit_point_ne
  LocalStar.GlobalOp.matUnit_ent LocalStar.GlobalOp.matUnit_mul LocalStar.GlobalOp.matUnit_mul_eq
  LocalStar.GlobalOp.matUnit_mul_ne LocalStar.GlobalOp.ind_memB_pt
  LocalStar.GlobalOp.matUnit_eq_matExt LocalStar.GlobalOp.matExt_units
  LocalStar.GlobalOp.primGen_zero LocalStar.GlobalOp.primGen_neg LocalStar.GlobalOp.primGen_sub
  LocalStar.GlobalOp.primGen_gsum LocalStar.GlobalOp.primGen_scalar
  LocalStar.GlobalOp.primGen_shiftWord LocalStar.GlobalOp.primGen_backWord
  LocalStar.GlobalOp.primGen_rootProj LocalStar.GlobalOp.primGen_matUnit
  LocalStar.GlobalOp.primGen_matExt LocalStar.GlobalOp.primGen_projS
  LocalStar.GlobalOp.shiftGen_cons LocalStar.GlobalOp.down_eq LocalStar.GlobalOp.alg_root
  LocalStar.GlobalOp.alg_cons LocalStar.GlobalOp.lapOp_generated LocalStar.GlobalOp.primGen_lapOp
  LocalStar.GlobalOp.rootProj_arity_zero LocalStar.GlobalOp.lapOp_arity_zero
  LocalStar.GlobalOp.back_shift_noncomm LocalStar.GlobalOp.prefProj_ne_id
  LocalStar.GlobalOp.arity_one_prefProj LocalStar.GlobalOp.prefSum_rootProj
  LocalStar.GlobalOp.near_mono LocalStar.GlobalOp.near_trans LocalStar.GlobalOp.band_congr
  LocalStar.GlobalOp.band_add LocalStar.GlobalOp.band_smul LocalStar.GlobalOp.band_comp
  LocalStar.GlobalOp.band_id LocalStar.GlobalOp.band_shiftGen LocalStar.GlobalOp.band_backGen
  LocalStar.GlobalOp.primGen_band LocalStar.GlobalOp.sumL_supp_witness
  LocalStar.GlobalOp.total_witness LocalStar.GlobalOp.total_congr LocalStar.GlobalOp.total_add
  LocalStar.GlobalOp.total_smul LocalStar.GlobalOp.total_point LocalStar.GlobalOp.collapse_point
  LocalStar.GlobalOp.collapse_not_primGen LocalStar.GlobalOp.primGen_proper
  LocalStar.GlobalOp.primGen_arity_zero LocalStar.GlobalOp.ent_scalar
  LocalStar.GlobalOp.scalar_of_comm_matUnits LocalStar.GlobalOp.scalar_central
  LocalStar.GlobalOp.central_congr LocalStar.GlobalOp.center_iff
  LocalStar.GlobalOp.center_scalar_unique LocalStar.GlobalOp.primGen_commutant_iff
  LocalStar.GlobalOp.primGen_center LocalStar.GlobalOp.swapW_nil LocalStar.GlobalOp.swapW_one
  LocalStar.GlobalOp.swapW_other LocalStar.GlobalOp.swapW_invol LocalStar.GlobalOp.swapW_injective
  LocalStar.GlobalOp.pt_swapW LocalStar.GlobalOp.swapOp_invol LocalStar.GlobalOp.swapOp_point
  LocalStar.GlobalOp.swapOp_root LocalStar.GlobalOp.swapOp_child LocalStar.GlobalOp.adU_congr
  LocalStar.GlobalOp.adU_add LocalStar.GlobalOp.adU_smul LocalStar.GlobalOp.adU_comp
  LocalStar.GlobalOp.adU_id LocalStar.GlobalOp.adU_invol LocalStar.GlobalOp.adU_matUnit
  LocalStar.GlobalOp.ind_memB_single LocalStar.GlobalOp.adU_rootProj
  LocalStar.GlobalOp.adU_rootProj_ne LocalStar.GlobalOp.root_not_canonical
  LocalStar.GlobalOp.nil_ne_appL_cons LocalStar.GlobalOp.adU_shift_not_shift
  LocalStar.GlobalOp.lap_diag LocalStar.GlobalOp.lap_diag_root LocalStar.GlobalOp.lap_diag_cons
  LocalStar.GlobalOp.natCast_ne_succ LocalStar.GlobalOp.lap_diag_root_iff
  LocalStar.GlobalOp.adU_lap_ne LocalStar.GlobalOp.pwb_point LocalStar.GlobalOp.pwb_mul_ext
  LocalStar.GlobalOp.pwb_mul_ret LocalStar.GlobalOp.pwb_mul_incomp LocalStar.GlobalOp.matUnit_pwb
  LocalStar.Task25Tests.d01 LocalStar.Task25Tests.h01 LocalStar.Task25Tests.test_b0_rootProj
  LocalStar.Task25Tests.test_b0_lap LocalStar.Task25Tests.test_b0_lap_formula
  LocalStar.Task25Tests.test_b0_center LocalStar.Task25Tests.test_b0_all_generated
  LocalStar.Task25Tests.test_b1_proper LocalStar.Task25Tests.test_b1_back_shift
  LocalStar.Task25Tests.test_b1_prefProj LocalStar.Task25Tests.test_b1_noncomm
  LocalStar.Task25Tests.test_b1_root_ne_zero LocalStar.Task25Tests.test_b1_lap_root
  LocalStar.Task25Tests.test_b1_lap_nonroot LocalStar.Task25Tests.test_b1_not_canonical
  LocalStar.Task25Tests.test_b2_back_shift_ne LocalStar.Task25Tests.test_b2_orth
  LocalStar.Task25Tests.test_b2_back_compose LocalStar.Task25Tests.test_b2_back_point
  LocalStar.Task25Tests.test_b2_back_point_zero LocalStar.Task25Tests.test_b2_unit_mul
  LocalStar.Task25Tests.test_b2_unit_mul_zero LocalStar.Task25Tests.test_b2_lap
  LocalStar.Task25Tests.test_b2_polycyclic LocalStar.Task25Tests.nodup_S4
  LocalStar.Task25Tests.test_b4_matExt LocalStar.Task25Tests.test_b4_proper
  LocalStar.Task25Tests.test_b4_lap LocalStar.Task25Tests.test_b4_lap_root
  LocalStar.Task25Tests.test_b4_lap_nonroot LocalStar.Task25Tests.test_b4_transport
  LocalStar.Task25Tests.test_b4_shift_not_preserved LocalStar.Task25Tests.test_b4_lap_moved
  LocalStar.Task25Tests.test_b4_center LocalStar.GlobalOp.optCons LocalStar.GlobalOp.stripList
  LocalStar.GlobalOp.backPot LocalStar.GlobalOp.backWord LocalStar.GlobalOp.backGen
  LocalStar.GlobalOp.prefProj LocalStar.GlobalOp.prefSum LocalStar.GlobalOp.rootProj
  LocalStar.GlobalOp.matUnit LocalStar.GlobalOp.PrimGen LocalStar.GlobalOp.lapGen
  LocalStar.GlobalOp.Near LocalStar.GlobalOp.Band LocalStar.GlobalOp.total
  LocalStar.GlobalOp.collapse LocalStar.GlobalOp.Central LocalStar.GlobalOp.swapW
  LocalStar.GlobalOp.swapPot LocalStar.GlobalOp.swapOp LocalStar.GlobalOp.adU
  LocalStar.GlobalOp.pwb LocalStar.Task25Tests.three LocalStar.Task25Tests.four
  LocalStar.Task25Tests.u1 LocalStar.Task25Tests.d0 LocalStar.Task25Tests.d1
  LocalStar.Task25Tests.h0 LocalStar.Task25Tests.h1

-- Task 26: scalar-free prefix algebra and its global representation -- every Task 26 declaration (generated by tools/gen_task26_lists.py)
#local_star_require
  LocalStar.PrefixPartial.pcmp_ext_spec LocalStar.PrefixPartial.pcmp_ret_spec
  LocalStar.PrefixPartial.pcmp_incomp_spec LocalStar.PrefixPartial.pcmp_appL
  LocalStar.PrefixPartial.pcmp_appL_cons LocalStar.PrefixPartial.mulP_pair
  LocalStar.PrefixPartial.mulP_ext LocalStar.PrefixPartial.mulP_ret
  LocalStar.PrefixPartial.mulP_incomp LocalStar.PrefixPartial.mulP_eq_mid
  LocalStar.PrefixPartial.zero_mulP LocalStar.PrefixPartial.mulP_zero
  LocalStar.PrefixPartial.one_mulP LocalStar.PrefixPartial.mulP_one
  LocalStar.PrefixPartial.pair_ne_zero LocalStar.PrefixPartial.one_ne_zero
  LocalStar.PrefixPartial.pair_inj LocalStar.PrefixPartial.mulP_total
  LocalStar.PrefixPartial.spre_appL LocalStar.PrefixPartial.eq_of_spre
  LocalStar.PrefixPartial.spre_appL_bind LocalStar.PrefixPartial.act_pair_appL
  LocalStar.PrefixPartial.act_pair_some LocalStar.PrefixPartial.act_pair_none
  LocalStar.PrefixPartial.optBind_none LocalStar.PrefixPartial.optBind_assoc
  LocalStar.PrefixPartial.act_mul LocalStar.PrefixPartial.appL_eq_left_self
  LocalStar.PrefixPartial.appL_eq_nil_left LocalStar.PrefixPartial.appL_eq_nil_right
  LocalStar.PrefixPartial.act_faithful LocalStar.PrefixPartial.mulP_assoc
  LocalStar.PrefixPartial.invP_invP LocalStar.PrefixPartial.invP_mulP
  LocalStar.PrefixPartial.mulP_inv_mulP LocalStar.PrefixPartial.inv_mulP_inv
  LocalStar.PrefixPartial.mulP_invP_pair LocalStar.PrefixPartial.invP_mulP_pair
  LocalStar.PrefixPartial.group_unit_iff LocalStar.PrefixPartial.idem_pair_self
  LocalStar.PrefixPartial.appL_self_nil LocalStar.PrefixPartial.idem_iff
  LocalStar.PrefixPartial.idem_nonzero_form LocalStar.PrefixPartial.idem_pair_comm
  LocalStar.PrefixPartial.idem_comm LocalStar.PrefixPartial.mulP_invP_idem
  LocalStar.PrefixPartial.inverse_unique LocalStar.PrefixPartial.inverse_monoid_with_zero
  LocalStar.PrefixPartial.act_invP LocalStar.PrefixPartial.arity_zero_carrier
  LocalStar.PrefixPartial.arity_zero_comm LocalStar.PrefixPartial.arity_zero_invP
  LocalStar.PrefixPartial.unary_comparable LocalStar.PrefixPartial.unary_mul_ne_zero
  LocalStar.PrefixPartial.fwd_mul LocalStar.PrefixPartial.bwd_mul
  LocalStar.PrefixPartial.unary_fwd_comm LocalStar.PrefixPartial.fwd_bwd_noncomm
  LocalStar.PrefixPartial.distinct_children_zero_product LocalStar.PrefixPartial.rW_appL
  LocalStar.PrefixPartial.sW_appL LocalStar.PrefixPartial.rs_pcmp
  LocalStar.PrefixPartial.polyEval_isHom LocalStar.PrefixPartial.polyEval_gens
  LocalStar.PrefixPartial.pair_factor LocalStar.PrefixPartial.pair_fwd_cons
  LocalStar.PrefixPartial.pair_bwd_cons LocalStar.PrefixPartial.polyEval_unique
  LocalStar.PrefixPartial.polyEval_self LocalStar.PrefixPartial.idem_le_iff
  LocalStar.PrefixPartial.single_prefix LocalStar.PrefixPartial.maxProperIdem_iff
  LocalStar.PrefixPartial.pair_single_injective LocalStar.PrefixPartial.maxProperIdem_orth
  LocalStar.PrefixPartial.below_unique_max LocalStar.PrefixPartial.arity_zero_no_max
  LocalStar.PrefixPartial.iso_preserves_max LocalStar.PrefixPartial.iso_first_level
  LocalStar.PrefixPartial.evalSym_appL LocalStar.PrefixPartial.evalSym_fwd
  LocalStar.PrefixPartial.evalSym_bwd LocalStar.PrefixPartial.evalSym_onto
  LocalStar.PrefixPartial.evalSym_not_injective LocalStar.PrefixPartial.unary_evalSym_ne_zero
  LocalStar.GlobalOp.spre_eq_stripPre LocalStar.GlobalOp.rho_pair LocalStar.GlobalOp.rho_zero
  LocalStar.GlobalOp.rho_one LocalStar.GlobalOp.rho_mul LocalStar.GlobalOp.rho_point
  LocalStar.GlobalOp.rho_pair_point_appL LocalStar.GlobalOp.rho_pair_point_none
  LocalStar.GlobalOp.ptOpt_injective LocalStar.GlobalOp.rho_faithful LocalStar.GlobalOp.rho_eqv_iff
  LocalStar.GlobalOp.rho_invP_pair LocalStar.GlobalOp.ptOpt_transpose
  LocalStar.GlobalOp.rho_invP_ent LocalStar.GlobalOp.gsum_appL LocalStar.GlobalOp.smul_zero_gend
  LocalStar.GlobalOp.ppTerms_spec LocalStar.GlobalOp.scaleTerms_spec
  LocalStar.GlobalOp.mulTerms_spec LocalStar.GlobalOp.rowTerms_spec
  LocalStar.GlobalOp.prodTerms_spec LocalStar.GlobalOp.span_congr LocalStar.GlobalOp.span_pair
  LocalStar.GlobalOp.span_rho LocalStar.GlobalOp.span_zero LocalStar.GlobalOp.span_add
  LocalStar.GlobalOp.span_smul LocalStar.GlobalOp.span_comp LocalStar.GlobalOp.span_id
  LocalStar.GlobalOp.span_shiftGen LocalStar.GlobalOp.span_backGen
  LocalStar.GlobalOp.span_of_primGen LocalStar.GlobalOp.primGen_rho
  LocalStar.GlobalOp.primGen_spanOp LocalStar.GlobalOp.primGen_of_span
  LocalStar.GlobalOp.primGen_iff_span LocalStar.GlobalOp.matUnit_in_span
  LocalStar.GlobalOp.matExt_in_span LocalStar.GlobalOp.lapOp_in_span
  LocalStar.GlobalOp.lapGen_in_span LocalStar.GlobalOp.span_proper
  LocalStar.GlobalOp.span_arity_zero LocalStar.GlobalOp.levelSum_eq_prefSum
  LocalStar.GlobalOp.rootDefect_eq LocalStar.GlobalOp.rootDefect_ne_zero
  LocalStar.GlobalOp.levelSum_ne_id LocalStar.GlobalOp.rootDefect_in_span
  LocalStar.GlobalOp.rootDefect_arity_zero LocalStar.Task26Tests.d01 LocalStar.Task26Tests.h01
  LocalStar.Task26Tests.test_b0_carrier LocalStar.Task26Tests.test_b0_one_one
  LocalStar.Task26Tests.test_b0_comm LocalStar.Task26Tests.test_b0_no_max
  LocalStar.Task26Tests.test_b0_defect LocalStar.Task26Tests.test_b1_back_fwd
  LocalStar.Task26Tests.test_b1_fwd_back LocalStar.Task26Tests.test_b1_noncomm
  LocalStar.Task26Tests.test_b1_deep LocalStar.Task26Tests.test_b1_no_zero_div
  LocalStar.Task26Tests.test_b1_fwd_comm LocalStar.Task26Tests.test_b1_history
  LocalStar.Task26Tests.test_b1_history_loss LocalStar.Task26Tests.test_b2_incomp
  LocalStar.Task26Tests.test_b2_incomp_general LocalStar.Task26Tests.test_b2_orth
  LocalStar.Task26Tests.test_b2_defect_ne_zero LocalStar.Task26Tests.test_b2_levelSum_ne_id
  LocalStar.Task26Tests.test_b2_proper LocalStar.Task26Tests.test_b4_caseA
  LocalStar.Task26Tests.test_b4_caseB LocalStar.Task26Tests.test_b4_caseC
  LocalStar.Task26Tests.test_b4_inverse LocalStar.Task26Tests.test_b4_max
  LocalStar.Task26Tests.test_b4_not_max LocalStar.Task26Tests.test_b4_faithful
  LocalStar.Task26Tests.test_b4_point LocalStar.Task26Tests.test_b4_mul_rep
  LocalStar.Task26Tests.test_b4_matUnit LocalStar.Task26Tests.test_b4_lap
  LocalStar.Task26Tests.test_b4_levelSum_ne_id LocalStar.Task26Tests.test_b4_primGen_shift
  LocalStar.PrefixPartial LocalStar.PrefixPartial.PCmp LocalStar.PrefixPartial.pcmp
  LocalStar.PrefixPartial.mulCmp LocalStar.PrefixPartial.mulP LocalStar.PrefixPartial.one
  LocalStar.PrefixPartial.invP LocalStar.PrefixPartial.spre LocalStar.PrefixPartial.act
  LocalStar.PrefixPartial.IsIdem LocalStar.PrefixPartial.MonoidZeroData
  LocalStar.PrefixPartial.PolyGens LocalStar.PrefixPartial.prefixMonoid
  LocalStar.PrefixPartial.prefixGens LocalStar.PrefixPartial.sW LocalStar.PrefixPartial.rW
  LocalStar.PrefixPartial.cmpVal LocalStar.PrefixPartial.polyEval
  LocalStar.PrefixPartial.MaxProperIdem LocalStar.PrefixPartial.GenSym
  LocalStar.PrefixPartial.symVal LocalStar.PrefixPartial.evalSym LocalStar.PrefixPartial.fwdHist
  LocalStar.PrefixPartial.bwdHist LocalStar.GlobalOp.rho LocalStar.GlobalOp.ptOpt
  LocalStar.GlobalOp.termOp LocalStar.GlobalOp.spanOp LocalStar.GlobalOp.InPrefixSpan
  LocalStar.GlobalOp.ppTerms LocalStar.GlobalOp.scaleTerms LocalStar.GlobalOp.mulTerms
  LocalStar.GlobalOp.rowTerms LocalStar.GlobalOp.prodTerms LocalStar.GlobalOp.levelSum
  LocalStar.Task26Tests.three LocalStar.Task26Tests.four LocalStar.Task26Tests.u1
  LocalStar.Task26Tests.d0 LocalStar.Task26Tests.d1 LocalStar.Task26Tests.h0
  LocalStar.Task26Tests.h1

-- Task 27: intrinsic reconstruction of the rooted word tree from PrefixPartial -- every Task 27 declaration (generated by tools/gen_task27_lists.py)
#local_star_require
  LocalStar.PrefixPartial.PIso.bwd_mul LocalStar.PrefixPartial.PIso.fwd_injective
  LocalStar.PrefixPartial.PIso.bwd_injective LocalStar.PrefixPartial.PIso.fwd_zero
  LocalStar.PrefixPartial.PIso.bwd_zero LocalStar.PrefixPartial.PIso.fwd_one
  LocalStar.PrefixPartial.PIso.bwd_one LocalStar.PrefixPartial.PIso.fwd_invP
  LocalStar.PrefixPartial.PIso.fwd_ne_zero LocalStar.PrefixPartial.PIso.fwd_ne_one
  LocalStar.PrefixPartial.PIso.fwd_idem LocalStar.PrefixPartial.PIso.fwd_idem_iff
  LocalStar.RootedRel.anc_single LocalStar.RootedRel.anc_map LocalStar.RootedRel.anc_transport
  LocalStar.RootedRel.isAnc_transport LocalStar.RootedRel.isNCA_transport
  LocalStar.RootedRel.rdist_transport LocalStar.PrefixWord.appL_snoc_cons
  LocalStar.PrefixWord.snoc_exists LocalStar.PrefixWord.snoc_ne_nil LocalStar.PrefixWord.snoc_inj
  LocalStar.PrefixWord.appL_left_cancel' LocalStar.PrefixWord.appL_eq_nil_left
  LocalStar.PrefixWord.appL_eq_nil_right LocalStar.PrefixWord.single_not_split
  LocalStar.PrefixWord.prefDesc_refl LocalStar.PrefixWord.prefDesc_trans
  LocalStar.PrefixWord.prefDesc_antisymm LocalStar.PrefixWord.prefDesc_nil
  LocalStar.PrefixWord.prefParent_prefDesc LocalStar.PrefixWord.reverse_nil
  LocalStar.PrefixWord.reverse_cons LocalStar.PrefixWord.reverse_appL
  LocalStar.PrefixWord.reverse_snoc LocalStar.PrefixWord.reverse_reverse
  LocalStar.PrefixWord.depth_reverse LocalStar.PrefixWord.reverse_injective
  LocalStar.PrefixWord.reverse_surjective LocalStar.PrefixWord.prefParent_iff_isParent_reverse
  LocalStar.PrefixWord.isParent_iff_prefParent_reverse
  LocalStar.PrefixWord.prefDesc_iff_isDesc_reverse LocalStar.PrefixWord.reverse_not_hom
  LocalStar.PrefixWord.reverse_unary LocalStar.PrefixWord.prefDesc_lcp_iff
  LocalStar.PrefixWord.lcp_prefDesc_left LocalStar.PrefixWord.lcp_prefDesc_right
  LocalStar.PrefixPartial.growth_parent_two LocalStar.PrefixPartial.prefix_parent_two
  LocalStar.PrefixPartial.growth_not_prefix LocalStar.PrefixPartial.prefix_not_growth
  LocalStar.PrefixPartial.orientation_arity_zero LocalStar.PrefixPartial.orientation_unary_words
  LocalStar.PrefixPartial.EStar.ext LocalStar.PrefixPartial.nzIdem_pair
  LocalStar.PrefixPartial.nzIdem_one LocalStar.PrefixPartial.nzIdem_iff
  LocalStar.PrefixPartial.ile_refl LocalStar.PrefixPartial.ile_antisymm
  LocalStar.PrefixPartial.ile_trans LocalStar.PrefixPartial.ile_one
  LocalStar.PrefixPartial.greatest_unique LocalStar.PrefixPartial.nzIdem_unique_word
  LocalStar.PrefixPartial.eWord_spec LocalStar.PrefixPartial.eWord_wordE
  LocalStar.PrefixPartial.wordE_eWord LocalStar.PrefixPartial.wordE_injective
  LocalStar.PrefixPartial.ile_pair_iff LocalStar.PrefixPartial.ele_wordE_iff
  LocalStar.PrefixPartial.ilt_pair_iff LocalStar.PrefixPartial.PIso.fwd_nzIdem
  LocalStar.PrefixPartial.PIso.fwd_nzIdem_iff LocalStar.PrefixPartial.PIso.ile_iff
  LocalStar.PrefixPartial.PIso.ilt_iff LocalStar.PrefixPartial.covers_pair_iff
  LocalStar.PrefixPartial.covers_nz_left LocalStar.PrefixPartial.covers_nz_right
  LocalStar.PrefixPartial.covers_iff_child LocalStar.PrefixPartial.child_injective
  LocalStar.PrefixPartial.exists_pred LocalStar.PrefixPartial.pred_unique
  LocalStar.PrefixPartial.one_no_pred LocalStar.PrefixPartial.PIso.covers_iff
  LocalStar.PrefixPartial.coverPath_extend LocalStar.PrefixPartial.coverPath_exists
  LocalStar.PrefixPartial.coverPath_unique LocalStar.PrefixPartial.coverPath_depth
  LocalStar.PrefixPartial.iDepth_pair_iff LocalStar.PrefixPartial.iDepth_one_iff
  LocalStar.PrefixPartial.iDepth_covers LocalStar.PrefixPartial.iDepth_exists_unique
  LocalStar.PrefixPartial.ne_of_iDepth_ne LocalStar.PrefixPartial.PIso.coverPath_map
  LocalStar.PrefixPartial.PIso.iDepth_iff LocalStar.PrefixPartial.common_upper_one
  LocalStar.PrefixPartial.isLCUB_lcp LocalStar.PrefixPartial.isLCUB_unique
  LocalStar.PrefixPartial.isLCUB_exists_unique LocalStar.PrefixPartial.PIso.isLCUB_iff
  LocalStar.PrefixPartial.mul_ne_zero_iff_comparable LocalStar.PrefixPartial.comparable_mul_ne_zero
  LocalStar.PrefixPartial.incomparable_mul_zero LocalStar.PrefixPartial.recon_vertex_bij
  LocalStar.PrefixPartial.recon_root LocalStar.PrefixPartial.recon_edges
  LocalStar.PrefixPartial.recon_edges_words LocalStar.PrefixPartial.recon_depth
  LocalStar.PrefixPartial.recon_ancestry LocalStar.PrefixPartial.recon_branching
  LocalStar.PrefixPartial.growthToE_eToGrowth LocalStar.PrefixPartial.eToGrowth_growthToE
  LocalStar.PrefixPartial.eToGrowth_root LocalStar.PrefixPartial.eToGrowth_edges
  LocalStar.PrefixPartial.eToGrowth_ancestry LocalStar.PrefixPartial.eToGrowth_depth
  LocalStar.PrefixPartial.orientation_test LocalStar.PrefixPartial.orientation_unary
  LocalStar.PrefixWord.anc_isParent_iff LocalStar.PrefixWord.isAnc_isParent_iff
  LocalStar.PrefixPartial.fullDomain_iff LocalStar.PrefixPartial.fullDomain_pair
  LocalStar.PrefixPartial.fullDomain_one LocalStar.PrefixPartial.fullDomain_mul
  LocalStar.PrefixPartial.not_fullDomain_zero LocalStar.PrefixPartial.fullDomain_unique_word
  LocalStar.PrefixPartial.fd_mul LocalStar.PrefixPartial.FDStar.ext
  LocalStar.PrefixPartial.fdWord_spec LocalStar.PrefixPartial.fdWord_wordFD
  LocalStar.PrefixPartial.wordFD_fdWord LocalStar.PrefixPartial.wordFD_appL
  LocalStar.PrefixPartial.wordFD_nil LocalStar.PrefixPartial.wordFD_injective
  LocalStar.PrefixPartial.fdWord_mul LocalStar.PrefixPartial.split_single
  LocalStar.PrefixPartial.irred_single LocalStar.PrefixPartial.irred_form
  LocalStar.PrefixPartial.irred_iff LocalStar.PrefixPartial.irred_single_injective
  LocalStar.PrefixPartial.fdProd_genList LocalStar.PrefixPartial.allIrred_genList
  LocalStar.PrefixPartial.fd_factor LocalStar.PrefixPartial.fdProd_allIrred
  LocalStar.PrefixPartial.fd_factor_unique LocalStar.PrefixPartial.PIso.fullDomain_iff
  LocalStar.PrefixPartial.PIso.irred_of LocalStar.PrefixPartial.PIso.irred_iff
  LocalStar.PrefixPartial.fdIso_irred LocalStar.PrefixPartial.parentFD_pair_iff
  LocalStar.PrefixPartial.parentFD_fd_right LocalStar.PrefixPartial.parentFD_cases
  LocalStar.PrefixPartial.one_no_parentFD LocalStar.PrefixPartial.exists_parentFD
  LocalStar.PrefixPartial.parentFD_unique LocalStar.PrefixPartial.root_unique
  LocalStar.PrefixPartial.distinct_children LocalStar.PrefixPartial.anc_parentFD_iff
  LocalStar.PrefixPartial.anc_one_iff LocalStar.PrefixPartial.reachable_from_one
  LocalStar.PrefixPartial.no_cycle LocalStar.PrefixPartial.isAnc_parentFD_iff
  LocalStar.PrefixPartial.fdTree_iso LocalStar.PrefixPartial.fdTree_anc
  LocalStar.PrefixPartial.rangeIdem_pair LocalStar.PrefixPartial.rangeIdem_idem
  LocalStar.PrefixPartial.rangeIdem_injective_fd LocalStar.PrefixPartial.rangeIdem_irred_max
  LocalStar.PrefixPartial.rangeIdem_injective LocalStar.PrefixPartial.rangeIdem_surjective
  LocalStar.PrefixPartial.PIso.rangeIdem LocalStar.PrefixPartial.rangeE_wordFD
  LocalStar.PrefixPartial.rangeE_bij LocalStar.PrefixPartial.literal_index_not_edge
  LocalStar.PrefixPartial.literal_index_unary LocalStar.PrefixPartial.eToFD_fdToE
  LocalStar.PrefixPartial.fdToE_eToFD LocalStar.PrefixPartial.fdToE_edges
  LocalStar.PrefixPartial.fdToE_root LocalStar.PrefixPartial.fd_branching
  LocalStar.PrefixPartial.first_level_both LocalStar.PrefixPartial.PIso.parentFD_iff
  LocalStar.PrefixPartial.PIso.fdMap_symm LocalStar.PrefixPartial.PIso.fdMap_symm'
  LocalStar.PrefixPartial.PIso.fdMap_edges LocalStar.PrefixPartial.PIso.eMap_symm
  LocalStar.PrefixPartial.PIso.eMap_symm' LocalStar.PrefixPartial.PIso.eMap_edges
  LocalStar.PrefixPartial.irred_nil_absurd LocalStar.PrefixPartial.irredLetter_spec
  LocalStar.PrefixPartial.childMap_spec LocalStar.PrefixPartial.childMap_symm_left
  LocalStar.PrefixPartial.childMap_symm_right LocalStar.PrefixPartial.childMap_injective
  LocalStar.PrefixPartial.childMap_surjective LocalStar.PrefixPartial.child_idx_lt_of_ne
  LocalStar.PrefixPartial.last_idx_ne LocalStar.PrefixPartial.shrinkMap_cases
  LocalStar.PrefixPartial.shrinkMap_injective LocalStar.PrefixPartial.child_inj_le
  LocalStar.PrefixPartial.child_bij_eq LocalStar.PrefixPartial.arity_invariant
  LocalStar.PrefixPartial.pcmp_mapL LocalStar.PrefixPartial.mapPP_zero
  LocalStar.PrefixPartial.mapPP_one LocalStar.PrefixPartial.mapPP_mul
  LocalStar.PrefixPartial.mapPP_invP LocalStar.PrefixPartial.mapL_comp
  LocalStar.PrefixPartial.mapL_id_of LocalStar.PrefixPartial.mapPP_comp_id
  LocalStar.PrefixPartial.permIso_childMap LocalStar.PrefixPartial.mapPP_depth
  LocalStar.PrefixPartial.perm_moves_label LocalStar.PrefixPartial.iso_fwd_fd
  LocalStar.PrefixPartial.iso_eq_mapPP LocalStar.PrefixPartial.iso_determined
  LocalStar.PrefixPartial.automorphism_classification LocalStar.PrefixPartial.edgeFD_parent
  LocalStar.PrefixPartial.parentFD_edge LocalStar.PrefixPartial.edgeFD_child_injective
  LocalStar.PrefixPartial.edgeFD_injective LocalStar.PrefixPartial.edgeFD_generator
  LocalStar.PrefixPartial.rootEdges_FD LocalStar.PrefixPartial.fwdHist_injective
  LocalStar.PrefixPartial.fwd_history_recorded LocalStar.PrefixPartial.mixed_history_lost
  LocalStar.PrefixPartial.history_leaves_fd LocalStar.PrefixPartial.units_trivial
  LocalStar.PrefixPartial.domain_range_recovery LocalStar.PrefixPartial.npo_pair_iff
  LocalStar.PrefixPartial.no_algebraic_selection LocalStar.PrefixPartial.twist_appL
  LocalStar.PrefixPartial.twist_invol LocalStar.PrefixPartial.twist_head
  LocalStar.PrefixPartial.twist_prefDesc LocalStar.PrefixPartial.twist_order_iff
  LocalStar.PrefixPartial.semilattice_extra_automorphism LocalStar.PrefixPartial.rdist_isParent_iff
  LocalStar.PrefixPartial.rdist_globalR LocalStar.PrefixPartial.rdist_exists_unique
  LocalStar.PrefixPartial.rdist_zero_iff LocalStar.PrefixPartial.rdist_symm
  LocalStar.PrefixPartial.pathLE_of_natCast_le LocalStar.PrefixPartial.rdist_triangle
  LocalStar.PrefixPartial.rdist_parent LocalStar.PrefixPartial.rdist_path_length
  LocalStar.PrefixPartial.rdist_fd_globalR LocalStar.PrefixPartial.fd_edge_resistance
  LocalStar.PrefixPartial.fd_path_resistance LocalStar.PrefixPartial.eParent_growth
  LocalStar.PrefixPartial.wordE_eq_growthToE LocalStar.PrefixPartial.rdist_e_globalR
  LocalStar.PrefixPartial.e_edge_resistance LocalStar.PrefixPartial.e_literal_mismatch
  LocalStar.PrefixPartial.PIso.rdist_fd LocalStar.PrefixPartial.PIso.rdist_e
  LocalStar.PrefixPartial.PIso.fdMap_wordFD LocalStar.PrefixPartial.globalR_iso_invariant
  LocalStar.Task27Tests.d01 LocalStar.Task27Tests.h01 LocalStar.Task27Tests.test_b0_no_irred
  LocalStar.Task27Tests.test_b0_fd_carrier LocalStar.Task27Tests.test_b0_root_only
  LocalStar.Task27Tests.test_b0_no_edges LocalStar.Task27Tests.test_b1_orientation_agree
  LocalStar.Task27Tests.test_b1_literal LocalStar.Task27Tests.test_b1_reverse
  LocalStar.Task27Tests.test_b1_depth3 LocalStar.Task27Tests.test_b2_orientation
  LocalStar.Task27Tests.test_b2_depth3 LocalStar.Task27Tests.test_b2_root_level
  LocalStar.Task27Tests.test_b2_comparable LocalStar.Task27Tests.test_b2_incomparable
  LocalStar.Task27Tests.test_b2_lcp_nonempty LocalStar.Task27Tests.test_b2_lcp_empty
  LocalStar.Task27Tests.test_b2_lcub LocalStar.Task27Tests.test_b2_lcub_root
  LocalStar.Task27Tests.test_b2_literal_not_edge LocalStar.Task27Tests.test_b2_factorization
  LocalStar.Task27Tests.test_b2_irred_distinct LocalStar.Task27Tests.test_b2_not_irred
  LocalStar.Task27Tests.test_b2_range LocalStar.Task27Tests.test_b2_reverse_bridge
  LocalStar.Task27Tests.test_b2_resistance_mismatch LocalStar.Task27Tests.test_b2_fd_distance
  LocalStar.Task27Tests.test_b4_swap_moves LocalStar.Task27Tests.test_b4_swap_childMap
  LocalStar.Task27Tests.test_b4_swap_preserves_covers
  LocalStar.Task27Tests.test_b4_automorphism_classified LocalStar.Task27Tests.test_b4_arity
  LocalStar.Task27Tests.test_b4_semilattice_extra LocalStar.Task27Tests.test_b4_distance_siblings
  LocalStar.Task27Tests.test_b4_globalR_invariant LocalStar.Task27Tests.test_b4_history
  LocalStar.PrefixPartial.PIso LocalStar.PrefixPartial.PIso.symm LocalStar.PrefixPartial.PIso.refl
  LocalStar.PrefixPartial.PIso.trans LocalStar.RootedRel.Anc LocalStar.RootedRel.IsAnc
  LocalStar.RootedRel.IsNCA LocalStar.RootedRel.RDist LocalStar.PrefixWord.PrefParent
  LocalStar.PrefixWord.PrefDesc LocalStar.PrefixWord.reverseWord LocalStar.PrefixWord.lcp
  LocalStar.PrefixPartial.NZIdem LocalStar.PrefixPartial.EStar LocalStar.PrefixPartial.ILE
  LocalStar.PrefixPartial.ILT LocalStar.PrefixPartial.ELE LocalStar.PrefixPartial.diagWord
  LocalStar.PrefixPartial.wordE LocalStar.PrefixPartial.eWord LocalStar.PrefixPartial.ICovers
  LocalStar.PrefixPartial.CoverPath LocalStar.PrefixPartial.IDepth LocalStar.PrefixPartial.IsLCUB
  LocalStar.PrefixPartial.ECovers LocalStar.PrefixPartial.eToGrowth
  LocalStar.PrefixPartial.growthToE LocalStar.PrefixPartial.FullDomain
  LocalStar.PrefixPartial.FDStar LocalStar.PrefixPartial.leftWord LocalStar.PrefixPartial.wordFD
  LocalStar.PrefixPartial.fdWord LocalStar.PrefixPartial.oneFD LocalStar.PrefixPartial.mulFD
  LocalStar.PrefixPartial.IsIrred LocalStar.PrefixPartial.fdProd LocalStar.PrefixPartial.AllIrred
  LocalStar.PrefixPartial.genList LocalStar.PrefixPartial.ParentFD
  LocalStar.PrefixPartial.ParentFDS LocalStar.PrefixPartial.rangeIdem
  LocalStar.PrefixPartial.rangeE LocalStar.PrefixPartial.fdToE LocalStar.PrefixPartial.eToFD
  LocalStar.PrefixPartial.PIso.fdMap LocalStar.PrefixPartial.PIso.eMap
  LocalStar.PrefixPartial.irredLetter LocalStar.PrefixPartial.childMap
  LocalStar.PrefixPartial.shrinkMap LocalStar.PrefixPartial.mapCmp LocalStar.PrefixPartial.mapPP
  LocalStar.PrefixPartial.permIso LocalStar.PrefixPartial.edgeFD LocalStar.PrefixPartial.twistWord
  LocalStar.PrefixPartial.EParent LocalStar.Task27Tests.three LocalStar.Task27Tests.four
  LocalStar.Task27Tests.u1 LocalStar.Task27Tests.d0 LocalStar.Task27Tests.d1
  LocalStar.Task27Tests.h0 LocalStar.Task27Tests.h1 LocalStar.Task27Tests.h2
  LocalStar.Task27Tests.swapIso

-- Task 28: independent presentation of PrefixPartial by generators and relations -- every Task 28 declaration (generated by tools/gen_task28_lists.py)
#local_star_require
  LocalStar.RawPrefixTerm.invRaw_invRaw LocalStar.RawPrefixTerm.bwd_fwd_ne_one
  LocalStar.RawPrefixTerm.ne_mul_left LocalStar.RawPrefixTerm.bracketing_distinct
  LocalStar.RawPrefixTerm.fwd_ne_bwd LocalStar.RawPrefixTerm.fwd_injective
  LocalStar.RawPrefixTerm.PresentedRel.congr LocalStar.RawPrefixTerm.PresentedRel.assoc'
  LocalStar.RawPrefixTerm.PresentedRel.one_left' LocalStar.RawPrefixTerm.PresentedRel.one_right'
  LocalStar.RawPrefixTerm.PresentedRel.zero_left' LocalStar.RawPrefixTerm.PresentedRel.zero_right'
  LocalStar.RawPrefixTerm.PresentedRel.match_gen'
  LocalStar.RawPrefixTerm.PresentedRel.distinct_gen' LocalStar.RawPrefixTerm.presentedRel_congr
  LocalStar.RawPrefixTerm.presentedRel_least LocalStar.RawPrefixTerm.invRaw_step
  LocalStar.RawPrefixTerm.invRaw_rel LocalStar.RawPrefixTerm.mapRaw_step
  LocalStar.RawPrefixTerm.mapRaw_rel LocalStar.PresentedPrefix.mk_eq_iff
  LocalStar.PresentedPrefix.mk_sound LocalStar.PresentedPrefix.ind
  LocalStar.PresentedPrefix.mk_surjective LocalStar.PresentedPrefix.mulQ_mk
  LocalStar.PresentedPrefix.invQ_mk LocalStar.PresentedPrefix.mulQ_assoc
  LocalStar.PresentedPrefix.oneQ_mulQ LocalStar.PresentedPrefix.mulQ_oneQ
  LocalStar.PresentedPrefix.zeroQ_mulQ LocalStar.PresentedPrefix.mulQ_zeroQ
  LocalStar.PresentedPrefix.bwdQ_fwdQ LocalStar.PresentedPrefix.bwdQ_fwdQ_ne
  LocalStar.PresentedPrefix.monoid_with_zero LocalStar.PresentedPrefix.invQ_invQ
  LocalStar.PresentedPrefix.invQ_mulQ LocalStar.PresentedPrefix.invQ_fwdQ
  LocalStar.PresentedPrefix.invQ_bwdQ LocalStar.PresentedPrefix.invQ_zeroQ
  LocalStar.PresentedPrefix.invQ_oneQ LocalStar.PresentedPrefix.nfQ_eq
  LocalStar.PresentedPrefix.fwdWordQ_cons LocalStar.PresentedPrefix.bwdWordQ_cons
  LocalStar.PresentedPrefix.bwd_fwd_cancel LocalStar.PresentedPrefix.bwd_fwd_clash
  LocalStar.PresentedPrefix.evalRaw_step LocalStar.PresentedPrefix.evalRaw_sound
  LocalStar.PresentedPrefix.evalPresented_mk LocalStar.PresentedPrefix.evalPresented_zeroQ
  LocalStar.PresentedPrefix.evalPresented_oneQ LocalStar.PresentedPrefix.evalPresented_fwdQ
  LocalStar.PresentedPrefix.evalPresented_bwdQ LocalStar.PresentedPrefix.evalPresented_mulQ
  LocalStar.PresentedPrefix.evalRaw_invRaw LocalStar.PresentedPrefix.evalPresented_invQ
  LocalStar.PresentedPrefix.evalRaw_fwdWord LocalStar.PresentedPrefix.evalRaw_bwdWord
  LocalStar.PresentedPrefix.evalRaw_nfTerm LocalStar.PresentedPrefix.evalPresented_surjective
  LocalStar.PresentedPrefix.ofPP_hom LocalStar.PresentedPrefix.sW_presGens
  LocalStar.PresentedPrefix.rW_presGens LocalStar.PresentedPrefix.ofPP_pair
  LocalStar.PresentedPrefix.ofPP_evalRaw LocalStar.PresentedPrefix.ofPP_evalPresented
  LocalStar.PresentedPrefix.evalPresented_ofPP LocalStar.PresentedPrefix.evalPresented_injective
  LocalStar.PresentedPrefix.completeness LocalStar.PresentedPrefix.rel_iff_eval
  LocalStar.PresentedPrefix.kernel_trivial LocalStar.PresentedPrefix.presIso_laws
  LocalStar.PresentedPrefix.ofPP_mul LocalStar.PresentedPrefix.ofPP_invP
  LocalStar.PresentedPrefix.invQ_law LocalStar.PresentedPrefix.evalRaw_canonTerm
  LocalStar.PresentedPrefix.canonTerm_injective LocalStar.PresentedPrefix.mk_canonTerm
  LocalStar.PresentedPrefix.normal_form_exists LocalStar.PresentedPrefix.normal_form_cases
  LocalStar.PresentedPrefix.nfQ_injective LocalStar.PresentedPrefix.zeroQ_ne_nfQ
  LocalStar.PresentedPrefix.eq_iff_canon LocalStar.PresentedPrefix.nfQ_mul
  LocalStar.PresentedPrefix.nfQ_mul_ext LocalStar.PresentedPrefix.nfQ_mul_ret
  LocalStar.PresentedPrefix.nfQ_mul_incomp LocalStar.PresentedPrefix.word_problem
  LocalStar.PresentedPrefix.rawEval_step LocalStar.PresentedPrefix.rawEval_rel
  LocalStar.PresentedPrefix.presLift_hom LocalStar.PresentedPrefix.presLift_unique
  LocalStar.PresentedPrefix.presLift_eq_polyEval LocalStar.PresentedPrefix.oneQ_ne_zeroQ
  LocalStar.PresentedPrefix.raw_cases_zero LocalStar.PresentedPrefix.arity_zero_two_elements
  LocalStar.PresentedPrefix.ne_zeroQ_iff LocalStar.PresentedPrefix.unary_mulQ_ne_zero
  LocalStar.PresentedPrefix.unary_fwd_comm LocalStar.PresentedPrefix.fwd_bwd_asymmetry
  LocalStar.PresentedPrefix.distinct_generators LocalStar.PresentedPrefix.history_collapse
  LocalStar.PresentedPrefix.bracketing_collapse LocalStar.PresentedPrefix.evalRaw_histTerm
  LocalStar.PresentedPrefix.evalPresented_fwdWordQ LocalStar.PresentedPrefix.evalPresented_nfQ
  LocalStar.PresentedPrefix.eq_iff_eval LocalStar.PresentedPrefix.eq_fwdWordQ_iff
  LocalStar.PresentedPrefix.fwdWordQ_appL LocalStar.PresentedPrefix.fwdWordQ_single
  LocalStar.PresentedPrefix.fullDomainQ_iff_eval LocalStar.PresentedPrefix.fullDomainQ_iff
  LocalStar.PresentedPrefix.fullDomainQ_fwdWordQ LocalStar.PresentedPrefix.fullDomainQ_mul
  LocalStar.PresentedPrefix.isIrredQ_iff_eval LocalStar.PresentedPrefix.isIrredQ_iff
  LocalStar.PresentedPrefix.fwdQ_injective LocalStar.PresentedPrefix.parentQ_iff_eval
  LocalStar.PresentedPrefix.parentQ_fwdWordQ_iff LocalStar.PresentedPrefix.FDQ.ext
  LocalStar.PresentedPrefix.qWord_wordQ LocalStar.PresentedPrefix.qWord_spec
  LocalStar.PresentedPrefix.wordQ_qWord LocalStar.PresentedPrefix.wordQ_nil
  LocalStar.PresentedPrefix.qWord_mulFDQ LocalStar.PresentedPrefix.parentQS_wordQ_iff
  LocalStar.PresentedPrefix.presTree_iso LocalStar.PresentedPrefix.presTree_agrees
  LocalStar.PresentedPrefix.root_characterization LocalStar.PresentedPrefix.presented_branching
  LocalStar.PresentedPrefix.presTree_anc LocalStar.PresentedPrefix.presTree_depth
  LocalStar.PresentedPrefix.presTree_no_cycle LocalStar.PresentedPrefix.presTree_edges
  LocalStar.PresentedPrefix.isIdemQ_iff_eval LocalStar.PresentedPrefix.isIdemQ_iff
  LocalStar.PresentedPrefix.idemQ_le_iff LocalStar.PresentedPrefix.maxProperIdemQ_iff_eval
  LocalStar.PresentedPrefix.evalPresented_fwd_bwd LocalStar.PresentedPrefix.maxProperIdemQ_iff
  LocalStar.PresentedPrefix.branching_reconstruction
  LocalStar.PresentedPrefix.PresAlgIso.toPIso_fwd
  LocalStar.PresentedPrefix.presented_arity_invariant LocalStar.PresentedPrefix.evalRaw_mapRaw
  LocalStar.PresentedPrefix.evalPresented_mapQ LocalStar.PresentedPrefix.inj_of_left_inv
  LocalStar.PresentedPrefix.presented_automorphism_classification
  LocalStar.PresentedPrefix.iso_moves_generators LocalStar.PresentedPrefix.lenQ_intrinsic
  LocalStar.PresentedPrefix.lenQ_one LocalStar.PresentedPrefix.lenQ_irred
  LocalStar.PresentedPrefix.lenQ_mul LocalStar.PresentedPrefix.wordQ_cons
  LocalStar.PresentedPrefix.lenQ_unique LocalStar.PresentedPrefix.lenQ_iso
  LocalStar.PresentedPrefix.lenQ_wordQ LocalStar.PresentedPrefix.depth_powWord
  LocalStar.PresentedPrefix.lenQ_attained LocalStar.PresentedPrefix.arity_zero_fd
  LocalStar.PresentedPrefix.unary_word_eq_of_depth LocalStar.PresentedPrefix.unary_length_iso
  LocalStar.PresentedPrefix.rdistQ_globalR LocalStar.PresentedPrefix.rdistQ_globalR_vertices
  LocalStar.PresentedPrefix.rdistQ_exists_unique LocalStar.PresentedPrefix.presQ_edge_resistance
  LocalStar.PresentedPrefix.lenQ_globalR LocalStar.PresentedPrefix.globalR_presIso_invariant
  LocalStar.PresentedPrefix.ac_ext LocalStar.PresentedPrefix.ac_mid
  LocalStar.PresentedPrefix.ac_ret LocalStar.PresentedPrefix.cancellation_balance
  LocalStar.PresentedPrefix.cancellation_unique LocalStar.PresentedPrefix.balance_invariant
  LocalStar.PresentedPrefix.profile_not_invariant
  LocalStar.PresentedPrefix.cancellation_count_example
  LocalStar.PresentedPrefix.zero_class_unbalanced LocalStar.PresentedPrefix.arity_zero_profile
  LocalStar.PresentedPrefixTests.d01 LocalStar.PresentedPrefixTests.h01
  LocalStar.PresentedPrefixTests.test_b0_two_elements
  LocalStar.PresentedPrefixTests.test_b0_bracketing
  LocalStar.PresentedPrefixTests.test_b0_fd_trivial LocalStar.PresentedPrefixTests.test_b0_decide
  LocalStar.PresentedPrefixTests.test_b1_nonzero_products
  LocalStar.PresentedPrefixTests.test_b1_asymmetry
  LocalStar.PresentedPrefixTests.test_b1_length_iso
  LocalStar.PresentedPrefixTests.test_b1_decide_cancel
  LocalStar.PresentedPrefixTests.test_b1_decide_not_one
  LocalStar.PresentedPrefixTests.test_b2_distinct
  LocalStar.PresentedPrefixTests.test_b2_decide_zero
  LocalStar.PresentedPrefixTests.test_b2_decide_prefix
  LocalStar.PresentedPrefixTests.test_b2_decide_distinct_nf
  LocalStar.PresentedPrefixTests.test_b2_history LocalStar.PresentedPrefixTests.test_b2_irred
  LocalStar.PresentedPrefixTests.test_b2_not_irred LocalStar.PresentedPrefixTests.test_b2_parent
  LocalStar.PresentedPrefixTests.test_b2_depth LocalStar.PresentedPrefixTests.test_b2_maxidem
  LocalStar.PresentedPrefixTests.test_b2_distance LocalStar.PresentedPrefixTests.test_b2_balance
  LocalStar.PresentedPrefixTests.test_b4_distinct
  LocalStar.PresentedPrefixTests.test_b4_decide_long LocalStar.PresentedPrefixTests.test_b4_length
  LocalStar.PresentedPrefixTests.test_b4_arity LocalStar.PresentedPrefixTests.test_b4_automorphism
  LocalStar.PresentedPrefixTests.test_b4_edge_resistance LocalStar.RawPrefixTerm
  LocalStar.RawPrefixTerm.fwdWord LocalStar.RawPrefixTerm.bwdWord LocalStar.RawPrefixTerm.nfTerm
  LocalStar.RawPrefixTerm.invRaw LocalStar.RawPrefixTerm.mapRaw
  LocalStar.RawPrefixTerm.PresentedStep LocalStar.RawPrefixTerm.PresentedRel LocalStar.presSetoid
  LocalStar.PresentedPrefix LocalStar.PresentedPrefix.mk LocalStar.PresentedPrefix.zeroQ
  LocalStar.PresentedPrefix.oneQ LocalStar.PresentedPrefix.fwdQ LocalStar.PresentedPrefix.bwdQ
  LocalStar.PresentedPrefix.mulQ LocalStar.PresentedPrefix.invQ LocalStar.PresentedPrefix.fwdWordQ
  LocalStar.PresentedPrefix.bwdWordQ LocalStar.PresentedPrefix.nfQ
  LocalStar.PresentedPrefix.evalRaw LocalStar.PresentedPrefix.evalPresented
  LocalStar.PresentedPrefix.presMonoid LocalStar.PresentedPrefix.presGens
  LocalStar.PresentedPrefix.ofPP LocalStar.PresentedPrefix.PresIso
  LocalStar.PresentedPrefix.presIso LocalStar.PresentedPrefix.canonTerm
  LocalStar.PresentedPrefix.decPP LocalStar.PresentedPrefix.decPresentedRel
  LocalStar.PresentedPrefix.decEqPresented LocalStar.PresentedPrefix.rawEval
  LocalStar.PresentedPrefix.presLift LocalStar.PresentedPrefix.histTerm
  LocalStar.PresentedPrefix.FullDomainQ LocalStar.PresentedPrefix.IsIrredQ
  LocalStar.PresentedPrefix.ParentQ LocalStar.PresentedPrefix.FDQ LocalStar.PresentedPrefix.wordQ
  LocalStar.PresentedPrefix.qWord LocalStar.PresentedPrefix.oneFDQ LocalStar.PresentedPrefix.mulFDQ
  LocalStar.PresentedPrefix.ParentQS LocalStar.PresentedPrefix.toFDStar
  LocalStar.PresentedPrefix.ofFDStar LocalStar.PresentedPrefix.edgeQ
  LocalStar.PresentedPrefix.IsIdemQ LocalStar.PresentedPrefix.MaxProperIdemQ
  LocalStar.PresentedPrefix.PresAlgIso LocalStar.PresentedPrefix.PresAlgIso.toPIso
  LocalStar.PresentedPrefix.PresAlgIso.ofPIso LocalStar.PresentedPrefix.mapQ
  LocalStar.PresentedPrefix.presPermIso LocalStar.PresentedPrefix.lenQ
  LocalStar.PresentedPrefix.powWord LocalStar.PresentedPrefix.fwdCount
  LocalStar.PresentedPrefix.bwdCount LocalStar.PresentedPrefixTests.three
  LocalStar.PresentedPrefixTests.four LocalStar.PresentedPrefixTests.u1
  LocalStar.PresentedPrefixTests.d0 LocalStar.PresentedPrefixTests.d1
  LocalStar.PresentedPrefixTests.h0 LocalStar.PresentedPrefixTests.h1
  LocalStar.PresentedPrefixTests.h3

-- Task 29: generator-independent presentation, unary universal property, group completion -- every Task 29 declaration (generated by tools/gen_task29_lists.py)
#local_star_require
  LocalStar.RawTermOn.invRawOn_invRawOn LocalStar.RawTermOn.mapRawOn_comp
  LocalStar.RawTermOn.mapRawOn_id LocalStar.RawTermOn.bwd_fwd_ne_one
  LocalStar.RawTermOn.ne_mul_left LocalStar.RawTermOn.bracketing_distinct
  LocalStar.RawTermOn.PresentedRelOn.congr LocalStar.RawTermOn.presentedRelOn_congr
  LocalStar.RawTermOn.presentedRelOn_least LocalStar.RawTermOn.invRawOn_rel
  LocalStar.RawTermOn.mapRawOn_rel LocalStar.RawTermOn.wordRel_ext
  LocalStar.RawTermOn.relEvalOn_step LocalStar.RawTermOn.relEvalOn_sound
  LocalStar.RawTermOn.relEvalOn_fwdWordOn LocalStar.RawTermOn.relEvalOn_bwdWordOn
  LocalStar.RawTermOn.relEvalOn_nfTermOn LocalStar.RawTermOn.relEvalOn_nf_injective
  LocalStar.PresentedOn.mk_eq_iff LocalStar.PresentedOn.mk_sound LocalStar.PresentedOn.ind
  LocalStar.PresentedOn.mulOn_mk LocalStar.PresentedOn.invOn_mk LocalStar.PresentedOn.mulOn_assoc
  LocalStar.PresentedOn.oneOn_mulOn LocalStar.PresentedOn.mulOn_oneOn
  LocalStar.PresentedOn.zeroOn_mulOn LocalStar.PresentedOn.mulOn_zeroOn
  LocalStar.PresentedOn.bwdOn_fwdOn LocalStar.PresentedOn.bwdOn_fwdOn_ne
  LocalStar.PresentedOn.invOn_invOn LocalStar.PresentedOn.invOn_mulOn
  LocalStar.PresentedOn.invOn_fwdOn LocalStar.PresentedOn.invOn_bwdOn
  LocalStar.PresentedOn.invOn_oneOn LocalStar.PresentedOn.invOn_zeroOn
  LocalStar.PresentedOn.nfOn_eq LocalStar.PresentedOn.fwdWordQ_nil
  LocalStar.PresentedOn.bwdWordQ_nil LocalStar.PresentedOn.fwdWordQ_cons
  LocalStar.PresentedOn.bwdWordQ_cons LocalStar.PresentedOn.fwdWordQ_single
  LocalStar.PresentedOn.fwdWordQ_appL LocalStar.PresentedOn.bwdWordQ_appL
  LocalStar.PresentedOn.invOn_fwdWordQ LocalStar.PresentedOn.bwd_fwd_cancel_appL
  LocalStar.PresentedOn.bwd_appL_fwd_cancel LocalStar.PresentedOn.bwd_fwd_clash
  LocalStar.PresentedOn.bwd_fwd_cons_cancel LocalStar.PresentedOn.relOn_mk
  LocalStar.PresentedOn.zeroOn_ne_oneOn LocalStar.PresentedOn.nfOn_ne_zeroOn
  LocalStar.PresentedOn.nfOn_injective LocalStar.PresentedOn.fwdWordQ_eq_nfOn
  LocalStar.PresentedOn.bwdWordQ_eq_nfOn LocalStar.PresentedOn.oneOn_eq_nfOn
  LocalStar.PresentedOn.fwdWordQ_injective LocalStar.PresentedOn.fwdOn_injective
  LocalStar.PresentedOn.fwdWordQ_ne_zeroOn LocalStar.PresentedOn.rawEvalOn_sound
  LocalStar.PresentedOn.liftOn_zeroOn LocalStar.PresentedOn.liftOn_oneOn
  LocalStar.PresentedOn.liftOn_fwdOn LocalStar.PresentedOn.liftOn_bwdOn
  LocalStar.PresentedOn.liftOn_mulOn LocalStar.PresentedOn.liftOn_unique
  LocalStar.PresentedOn.liftOn_self LocalStar.PresentedOn.history_noninjective
  LocalStar.PresentedOn.mk_not_injective LocalStar.PresentedOn.bracketing_collapse
  LocalStar.PresentedOn.nf_mul_reassoc LocalStar.PresentedOn.nf_mul_fwd
  LocalStar.PresentedOn.nf_mul_bwd LocalStar.PresentedOn.nf_mul_zero
  LocalStar.PresentedOn.bwdOn_eq_nfOn LocalStar.PresentedOn.fwdOn_eq_nfOn
  LocalStar.PresentedOn.bwd_fwd_trichotomy LocalStar.PresentedOn.nf_mul_isNF
  LocalStar.PresentedOn.isNF_mul LocalStar.PresentedOn.nf_exists_of_dec
  LocalStar.PresentedOn.dec_of_nf_exists LocalStar.PresentedOn.nf_exists_iff_dec
  LocalStar.PresentedOn.relOn_isNF_injective LocalStar.PresentedOn.completeness_of_dec
  LocalStar.PresentedOn.mk_nfToRaw LocalStar.PresentedOn.nfToQ_injective
  LocalStar.PresentedOn.bwd_fwd_pcmpOn LocalStar.PresentedOn.nfToQ_nfMulOn
  LocalStar.PresentedOn.normalizeOn_correct LocalStar.PresentedOn.normalizeOn_rel
  LocalStar.PresentedOn.normalizeOn_sound LocalStar.PresentedOn.word_problem_on
  LocalStar.PresentedOn.nf_exists LocalStar.PresentedOn.completeness_on
  LocalStar.PresentedOn.relOn_mulOn LocalStar.PresentedOn.relOn_nfOn
  LocalStar.PresentedOn.bwdWordQ_fwdWordQ LocalStar.PresentedOn.fullDomain_fwdWordQ
  LocalStar.PresentedOn.fullDomain_oneOn LocalStar.PresentedOn.fullDomain_fwdOn
  LocalStar.PresentedOn.fullDomain_mulOn LocalStar.PresentedOn.total_of_leftInv
  LocalStar.PresentedOn.nf_leftInv_eq LocalStar.PresentedOn.leftInv_iff
  LocalStar.PresentedOn.fullDomain_iff LocalStar.PresentedOn.fullDomain_iff_leftInv
  LocalStar.PresentedOn.fdOn_ext LocalStar.PresentedOn.wordFD_nil LocalStar.PresentedOn.wordFD_appL
  LocalStar.PresentedOn.wordFD_isHom LocalStar.PresentedOn.wordFD_injective
  LocalStar.PresentedOn.wordFD_surjective LocalStar.PresentedOn.fwdPartOn_nfOn
  LocalStar.PresentedOn.fwdPartOn_fwdWordQ LocalStar.PresentedOn.fdWord_wordFD
  LocalStar.PresentedOn.wordFD_fdWord LocalStar.PresentedOn.fd_word_iso
  LocalStar.PresentedOn.fdWord_mul LocalStar.PresentedOn.split_single_on
  LocalStar.PresentedOn.fwdOn_ne_oneOn LocalStar.PresentedOn.irred_iff
  LocalStar.PresentedOn.parent_iff LocalStar.PresentedOn.fd_tree_iso
  LocalStar.PresentedOn.right_mul_tail LocalStar.PresentedOn.AlgIsoOn.toFun_injective
  LocalStar.PresentedOn.AlgIsoOn.invFun_mul LocalStar.PresentedOn.AlgIsoOn.map_one
  LocalStar.PresentedOn.AlgIsoOn.map_zero LocalStar.PresentedOn.AlgIsoOn.leftInv_map
  LocalStar.PresentedOn.AlgIsoOn.irred_map LocalStar.PresentedOn.mapOn_mk
  LocalStar.PresentedOn.mapOn_mul LocalStar.PresentedOn.mapOn_comp
  LocalStar.PresentedOn.mapOn_id_of LocalStar.PresentedOn.equiv_toFun_injective
  LocalStar.PresentedOn.equiv_invFun_injective LocalStar.PresentedOn.isoOfEquiv_fwdOn
  LocalStar.PresentedOn.isoOfEquiv_bwdOn LocalStar.PresentedOn.leftInv_fwdOn_unique
  LocalStar.PresentedOn.headOf_single LocalStar.PresentedOn.headOf_eq LocalStar.PresentedOn.decProp
  LocalStar.PresentedOn.gen_image LocalStar.PresentedOn.fwdPartOn_fwdOn
  LocalStar.PresentedOn.gen_part_ne_nil LocalStar.PresentedOn.genMap_spec
  LocalStar.PresentedOn.genMap_bwd LocalStar.PresentedOn.genMap_symm_left
  LocalStar.PresentedOn.genMap_symm_right LocalStar.PresentedOn.genMap_injective
  LocalStar.PresentedOn.genMap_surjective LocalStar.PresentedOn.iso_determined
  LocalStar.PresentedOn.iso_ext_of_genMap LocalStar.PresentedOn.genMap_isoOfEquiv
  LocalStar.PresentedOn.iso_classification LocalStar.PresentedOn.automorphism_classification
  LocalStar.PresentedOn.empty_alphabet_two_elements
  LocalStar.PresentedOn.two_generators_zero_product LocalStar.PresentedOn.incompatible_prefix_zero
  LocalStar.PresentedOn.two_generators_noncomm LocalStar.PresentedOn.trivial_alphabet_fwd_comm
  LocalStar.GenericComparison.rawOfPrefix_rawToPrefix
  LocalStar.GenericComparison.rawToPrefix_rawOfPrefix LocalStar.GenericComparison.rawToPrefix_rel
  LocalStar.GenericComparison.rawOfPrefix_rel LocalStar.GenericComparison.presToGen_genToPres
  LocalStar.GenericComparison.genToPres_presToGen LocalStar.GenericComparison.genToPres_mul
  LocalStar.GenericComparison.presToGen_mul LocalStar.GenericComparison.comparison_iso
  LocalStar.GenericComparison.rawToPrefix_fwdWordOn
  LocalStar.GenericComparison.rawToPrefix_bwdWordOn LocalStar.GenericComparison.genToPres_fwdWordQ
  LocalStar.GenericComparison.genToPres_nfOn LocalStar.GenericComparison.genToPres_nfToQ
  LocalStar.GenericComparison.normalize_compat LocalStar.GenericComparison.relOn_iff_act
  LocalStar.GenericComparison.liftOn_compat LocalStar.GenericComparison.fullDomain_compat
  LocalStar.GenericComparison.fd_compat LocalStar.GenericComparison.fdWord_compat
  LocalStar.GenericComparison.parent_compat LocalStar.GenericComparison.task27_compat
  LocalStar.GenericComparison.generic_arity_invariant LocalStar.UnaryUniversal.treeNLift_eq_lift
  LocalStar.UnaryUniversal.treeNLift_zero LocalStar.UnaryUniversal.treeNLift_add
  LocalStar.UnaryUniversal.treeNLift_one LocalStar.UnaryUniversal.single_eq_one
  LocalStar.UnaryUniversal.treeNLift_unique LocalStar.UnaryUniversal.unary_free_monoid
  LocalStar.UnaryUniversal.treeNLift_self LocalStar.UnaryUniversal.CommGroupData.inv_right
  LocalStar.UnaryUniversal.CommGroupData.eq_inv_of LocalStar.UnaryUniversal.CommGroupData.swap_mid
  LocalStar.UnaryUniversal.CommGroupData.inv_op LocalStar.UnaryUniversal.CommGroupData.inv_unit
  LocalStar.UnaryUniversal.CommGroupData.diff_eq LocalStar.UnaryUniversal.zLift_mkZ
  LocalStar.UnaryUniversal.zLift_add LocalStar.UnaryUniversal.zLift_ofN
  LocalStar.UnaryUniversal.zLift_unique LocalStar.UnaryUniversal.treeZ_group_completion
  LocalStar.UnaryPresented.treeN_eq_word LocalStar.UnaryPresented.treeNToFD_add
  LocalStar.UnaryPresented.fd_unary_iso LocalStar.UnaryPresented.fdToTreeN_mul
  LocalStar.UnaryPresented.fd_unary_free LocalStar.UnaryPresented.fd_unary_comm
  LocalStar.UnaryPresented.mapRawOn_fwdWordOn LocalStar.UnaryPresented.unaryToFDQ_val
  LocalStar.UnaryPresented.depth_treeN LocalStar.UnaryPresented.unary_length_compat
  LocalStar.Task29Tests.test_empty_two_elements LocalStar.Task29Tests.test_unit_fd_iso
  LocalStar.Task29Tests.test_unit_gen_length LocalStar.Task29Tests.test_unit_three
  LocalStar.Task29Tests.test_unit_comm LocalStar.Task29Tests.test_unit_length_compat
  LocalStar.Task29Tests.test_b1_decide_not_one LocalStar.Task29Tests.test_b2_decide_zero
  LocalStar.Task29Tests.test_b2_decide_prefix LocalStar.Task29Tests.test_b2_noncomm
  LocalStar.Task29Tests.test_b2_zero_divisors LocalStar.Task29Tests.test_b2_irred
  LocalStar.Task29Tests.test_b2_not_irred LocalStar.Task29Tests.test_b2_parent
  LocalStar.Task29Tests.test_b2_comparison LocalStar.Task29Tests.test_b2_history
  LocalStar.Task29Tests.swap2_swap2 LocalStar.Task29Tests.test_b2_automorphism
  LocalStar.Task29Tests.natCast_two_eq' LocalStar.Task29Tests.test_b2_distance_value
  LocalStar.Task29Tests.test_b2_distance_not_one LocalStar.Task29Tests.test_b4_resistance_values
  LocalStar.Task29Tests.test_b4_decide_long LocalStar.Task29Tests.test_b4_decide_not
  LocalStar.Task29Tests.test_arity_four_two LocalStar.Task29Tests.test_generic_arity_four_two
  LocalStar.Task29Tests.test_omega_decide LocalStar.Task29Tests.test_omega_zero
  LocalStar.Task29Tests.test_omega_irred LocalStar.Task29Tests.test_treeNLift_value
  LocalStar.Task29Tests.test_treeNLift_identity LocalStar.RawTermOn LocalStar.RawTermOn.fwdWordOn
  LocalStar.RawTermOn.bwdWordOn LocalStar.RawTermOn.nfTermOn LocalStar.RawTermOn.invRawOn
  LocalStar.RawTermOn.mapRawOn LocalStar.RawTermOn.PresentedStepOn
  LocalStar.RawTermOn.PresentedRelOn LocalStar.RawTermOn.WordRelOn LocalStar.RawTermOn.relEvalOn
  LocalStar.presSetoidOn LocalStar.PresentedOn LocalStar.PresentedOn.mk
  LocalStar.PresentedOn.zeroOn LocalStar.PresentedOn.oneOn LocalStar.PresentedOn.fwdOn
  LocalStar.PresentedOn.bwdOn LocalStar.PresentedOn.mulOn LocalStar.PresentedOn.invOn
  LocalStar.PresentedOn.presMonoidOn LocalStar.PresentedOn.fwdWordQ LocalStar.PresentedOn.bwdWordQ
  LocalStar.PresentedOn.nfOn LocalStar.PresentedOn.relOn LocalStar.PresentedOn.PolyGensOn
  LocalStar.PresentedOn.rawEvalOn LocalStar.PresentedOn.liftOn LocalStar.PresentedOn.presGensOn
  LocalStar.PresentedOn.IsNFOn LocalStar.PresentedOn.NormalFormOn LocalStar.PresentedOn.PCmpOn
  LocalStar.PresentedOn.pcmpOn LocalStar.PresentedOn.nfMulOn LocalStar.PresentedOn.normalizeOn
  LocalStar.PresentedOn.nfToQ LocalStar.PresentedOn.nfToRaw LocalStar.PresentedOn.decEqNormalFormOn
  LocalStar.PresentedOn.instDecEqNormalFormOn LocalStar.PresentedOn.pcmpVal
  LocalStar.PresentedOn.decPresentedRelOn LocalStar.PresentedOn.decEqPresentedOn
  LocalStar.PresentedOn.FullDomainOn LocalStar.PresentedOn.FDOn LocalStar.PresentedOn.oneFDOn
  LocalStar.PresentedOn.mulFDOn LocalStar.PresentedOn.fdMonoidOn LocalStar.PresentedOn.wordFD
  LocalStar.PresentedOn.nfFwdPart LocalStar.PresentedOn.fwdPartOn LocalStar.PresentedOn.fdWord
  LocalStar.PresentedOn.IsIrredOn LocalStar.PresentedOn.ParentOn LocalStar.PresentedOn.ParentFDOn
  LocalStar.PresentedOn.AlgIsoOn LocalStar.PresentedOn.AlphaEquiv
  LocalStar.PresentedOn.AlgIsoOn.symm LocalStar.PresentedOn.mapOn LocalStar.PresentedOn.isoOfEquiv
  LocalStar.PresentedOn.headOf LocalStar.PresentedOn.genMap LocalStar.PresentedOn.equivOfIso
  LocalStar.GenericComparison.rawToPrefix LocalStar.GenericComparison.rawOfPrefix
  LocalStar.GenericComparison.genToPres LocalStar.GenericComparison.presToGen
  LocalStar.GenericComparison.nfToPP LocalStar.GenericComparison.toGensOn
  LocalStar.GenericComparison.fdToFDQ LocalStar.GenericComparison.toPresAlgIso
  LocalStar.GenericComparison.ofPresAlgIso LocalStar.GenericComparison.childEquivOfPresAlgIso
  LocalStar.UnaryUniversal.treeNLift LocalStar.UnaryUniversal.treeNMonoid
  LocalStar.UnaryUniversal.CommGroupData LocalStar.UnaryUniversal.zLift
  LocalStar.UnaryPresented.decEqUnitChild LocalStar.UnaryPresented.treeNToFD
  LocalStar.UnaryPresented.fdToTreeN LocalStar.UnaryPresented.genFD
  LocalStar.UnaryPresented.childOne LocalStar.UnaryPresented.unitEquiv
  LocalStar.UnaryPresented.unaryToFDQ LocalStar.Task29Tests.swap2 LocalStar.Task29Tests.swapEquiv

-- Task 30: structural atlas: completions, metric/weak topologies, barycentric metric, manifold obstructions -- every Task 30 declaration (generated by tools/gen_task30_lists.py)
#local_star_require
  MetricTop.ball_mono MetricTop.mem_ball_self MetricTop.pos_sub_of_lt MetricTop.lt_of_add_lt_sub
  MetricTop.ball_open MetricTop.mopen_iff_radius MetricTop.open_saturated MetricTop.separate_of_pos
  MetricTop.ne_of_pos MetricTop.continuous_of_lipschitz MetricTop.isometry_preimage_open
  MetricTop.isometry_ball LocalStar.EdgeL1.le_sumL_of_mem LocalStar.EdgeL1.term_zero
  LocalStar.EdgeL1.carrier_vanish_left LocalStar.EdgeL1.carrier_vanish_right
  LocalStar.EdgeL1.l1dist_witness LocalStar.EdgeL1.l1dist_eqv LocalStar.EdgeL1.l1dist_symm
  LocalStar.EdgeL1.l1dist_nonneg LocalStar.EdgeL1.l1dist_self LocalStar.EdgeL1.l1dist_triangle
  LocalStar.EdgeL1.l1dist_eq_zero_iff LocalStar.EdgeL1.abs_le_l1dist LocalStar.EdgeL1.abs_ind_sub
  LocalStar.EdgeL1.ecoord_vanish_carrier LocalStar.EdgeL1.l1dist_of_ecoord
  LocalStar.SComplex.bdist_witness LocalStar.SComplex.bdist_eqv LocalStar.SComplex.bdist_symm
  LocalStar.SComplex.bdist_nonneg LocalStar.SComplex.bdist_self LocalStar.SComplex.bdist_triangle
  LocalStar.SComplex.bdist_eq_zero_iff LocalStar.SComplex.bdist_pos_of_not_eqv
  LocalStar.SComplex.bdist_vertex LocalStar.SComplex.baryOpen_saturated
  LocalStar.SComplex.bary_ball_open LocalStar.SComplex.separate_of_not_eqv
  LocalStar.SComplex.abs_realize_sub_le LocalStar.SComplex.realize_continuous
  LocalStar.SComplex.bdistE_mk LocalStar.SComplex.mk_eq_mk_iff
  LocalStar.SComplex.bdistE_eq_zero_iff LocalStar.SComplex.mk_isometry LocalStar.SComplex.separateE
  LocalStar.SComplex.realize_vanish_face LocalStar.SComplex.bdist_on_face
  LocalStar.SComplex.faceDist_incl LocalStar.SComplex.facePt_isometry
  LocalStar.SComplex.faceIncl_isometry LocalStar.SComplex.face_restrict_open
  LocalStar.SComplex.point_in_face LocalStar.SComplex.add_nonneg' LocalStar.SComplex.one_sub_nonneg
  LocalStar.SComplex.dedup_vanish_left LocalStar.SComplex.dedup_vanish_right
  LocalStar.SComplex.mixCoef_vanish LocalStar.SComplex.mixPt_coef LocalStar.SComplex.realize_mix
  LocalStar.SComplex.mix_sub LocalStar.SComplex.bdist_mix LocalStar.SComplex.abs_sumL_le'
  LocalStar.SComplex.sumL_ecoord_carrier LocalStar.SComplex.realize_sub_on_face
  LocalStar.SComplex.bdist_le_coef LocalStar.SComplex.mul_lt_mul_left_pos
  LocalStar.SComplex.lt_add_one_self LocalStar.SComplex.metric_open_weak_open
  LocalStar.SComplex.exists_eps_below LocalStar.SComplex.weight_bound
  LocalStar.SComplex.weightedU_weakOpen LocalStar.SComplex.weightedU_root
  LocalStar.SComplex.globalR_root_left LocalStar.SComplex.weighted_witness
  LocalStar.SComplex.weightedU_not_open LocalStar.SComplex.weak_strictly_finer
  LocalStar.SComplex.sumL_one_count LocalStar.SComplex.count_pos_of_nonempty
  LocalStar.SComplex.uniformFn_out LocalStar.SComplex.uniformFn_in
  LocalStar.SComplex.uniformPt_relInt LocalStar.SComplex.local_face_near_vertex
  LocalStar.SComplex.local_unbounded_dim_chain LocalStar.SComplex.exists_near_not_eqv
  LocalStar.SComplex.bary_not_isolated LocalStar.SComplex.no_zero_dim_chart_bary
  LocalStar.SComplex.BaryMetricExamples.d0_ne_d1 LocalStar.SComplex.BaryMetricExamples.h0_ne_h1
  LocalStar.SComplex.BaryMetricExamples.test_b1_root_child
  LocalStar.SComplex.BaryMetricExamples.test_b2_root_child
  LocalStar.SComplex.BaryMetricExamples.test_b2_parent_child
  LocalStar.SComplex.BaryMetricExamples.test_b2_siblings
  LocalStar.SComplex.BaryMetricExamples.test_b2_depth_two
  LocalStar.SComplex.BaryMetricExamples.test_b4_siblings
  LocalStar.SComplex.BaryMetricExamples.test_b4_nonzero
  LocalStar.SComplex.BaryMetricExamples.test_b0_trivial
  LocalStar.SComplex.BaryMetricExamples.test_witness_collapse
  LocalStar.SComplex.BaryMetricExamples.half_nonneg
  LocalStar.SComplex.BaryMetricExamples.half_le_one
  LocalStar.SComplex.BaryMetricExamples.test_b2_midpoint
  LocalStar.SComplex.BaryMetricExamples.test_b2_separated
  LocalStar.SComplex.BaryMetricExamples.test_b1_weak_strict
  LocalStar.SComplex.BaryMetricExamples.test_b4_local_dim RayUniform.modLimit_agree
  RayUniform.modLimit_converges RayUniform.rayLimit_unique RayUniform.modLimit_indep
  RayUniform.coherent_cauchyMod RayUniform.modLimit_coherent RayUniform.modLimit_eq_coherentLimit
  RayUniform.rayCauchy_of_mod RayUniform.rayCauchy_of_converges RayUniform.rayLimit_of_choice
  RayUniform.converges_of_exists_mod RayUniform.rayConverges_iff_open RayUniform.ray_b0_empty
  RayUniform.fan_b1 RayUniform.le_depthMax RayUniform.fan_of_compact RayUniform.mem_consAll
  RayUniform.consAll_depth RayUniform.inL_appL_or RayUniform.mem_extendAll
  RayUniform.extendAll_depth RayUniform.allWords_depth RayUniform.prefixAt_mem_allWords
  RayUniform.list_choice RayUniform.compact_of_fan RayUniform.compact_iff_fan
  RayUniform.compact_iff_fan_child RayUniform.compact_b1 RayUniform.compact_b0
  LocalStar.VertexRay.prefixRays_agree LocalStar.VertexRay.prefixRays_cauchyMod
  LocalStar.VertexRay.prefixRays_converge LocalStar.VertexRay.prefixRays_limit
  LocalStar.VertexRay.vertex_vs_ray LocalStar.VertexRay.vertex_completion_trivial
  TreeR.repDiag_close TreeR.three_le TreeR.repDiag_isCauchy TreeR.rcauchy_of_repDiag
  TreeR.rcauchy_iff_repDiag TreeR.close_shift TreeR.repDiag_converges_iff TreeR.repDiag_isModulus
  TreeR.repLimit_converges TreeR.repComplete_of_ratModSel TreeR.modulusFree_of_lifting_ratSel
  TreeR.bumpVal_self TreeR.bumpVal_ne TreeR.ne_of_succ_le TreeR.mkR_bump
  TreeR.rawDiag_counterexample TreeR.choice_atlas TreeR.neg_lt_neg' TreeR.add_lt_add_left'
  TreeR.add_lt_add' TreeR.ball_open TreeR.interval_open TreeR.isOpen_iff_intervals
  TreeR.ball_translate TreeR.add_neg_cancel_right' TreeR.translate_open TreeR.ball_neg
  TreeR.neg_open TreeR.ofQ_eps_half TreeR.ball_add TreeR.add_continuous TreeR.separate_of_apart
  TreeR.ball_rclose TreeR.rclose_ball TreeR.ball_zero_iff TreeR.ball_to_zero
  TreeR.intervalsConnected_iff_origin LocalStar.SpaceAtlas.energy_scalar_transfer
  LocalStar.SpaceAtlas.energy_needs_scalar LocalStar.SpaceAtlas.boundary_atlas
  LocalStar.SpaceAtlas.omega_not_locally_compact LocalStar.SpaceAtlas.unary_boundary_atlas
  LocalStar.Task30Tests.d0_ne_d1 LocalStar.Task30Tests.h0_ne_h1
  LocalStar.Task30Tests.test_b0_no_ray LocalStar.Task30Tests.test_b0_compact
  LocalStar.Task30Tests.test_b1_compact LocalStar.Task30Tests.test_b2_prefix_limit
  LocalStar.Task30Tests.test_b2_modulus_indep LocalStar.Task30Tests.test_b2_terms_differ
  LocalStar.Task30Tests.test_b2_vertex_vs_ray LocalStar.Task30Tests.test_b2_compact_iff_fan
  LocalStar.Task30Tests.test_b4_l1_siblings LocalStar.Task30Tests.test_b2_l1_depth_two
  LocalStar.Task30Tests.test_b1_l1_parent_child LocalStar.Task30Tests.test_witness_zero
  LocalStar.Task30Tests.test_qstar_separated LocalStar.Task30Tests.test_raw_diagonal_fails
  LocalStar.Task30Tests.test_repDiag_agrees LocalStar.Task30Tests.test_translate_one
  LocalStar.Task30Tests.test_interval_open MetricTop.PseudoDist MetricTop.absDist MetricTop.Ball
  MetricTop.MOpen MetricTop.topology MetricTop.Lipschitz1 MetricTop.Isometry
  LocalStar.EdgeL1.carrier LocalStar.EdgeL1.l1dist LocalStar.EdgeL1.l1Dist LocalStar.SComplex.bdist
  LocalStar.SComplex.baryDist LocalStar.SComplex.baryTopology LocalStar.SComplex.BaryPtE
  LocalStar.SComplex.BaryPtE.mk LocalStar.SComplex.bdistE LocalStar.SComplex.baryDistE
  LocalStar.SComplex.baryTopologyE LocalStar.SComplex.faceDist LocalStar.SComplex.FacePt
  LocalStar.SComplex.faceDistP LocalStar.SComplex.mixCoef LocalStar.SComplex.mixPt
  LocalStar.SComplex.coefDist LocalStar.SComplex.WeakOpen LocalStar.SComplex.weakTopology
  LocalStar.SComplex.WeightedU LocalStar.SComplex.uniformFn LocalStar.SComplex.uniformPt
  LocalStar.SComplex.BaryMetricExamples.u1 LocalStar.SComplex.BaryMetricExamples.d0
  LocalStar.SComplex.BaryMetricExamples.d1 LocalStar.SComplex.BaryMetricExamples.four
  LocalStar.SComplex.BaryMetricExamples.h0 LocalStar.SComplex.BaryMetricExamples.h1
  LocalStar.SComplex.BaryMetricExamples.vertexPtW RayUniform.RayCauchyMod RayUniform.modLimit
  RayUniform.RayConverges RayUniform.RayCauchy RayUniform.FanPrinciple RayUniform.depthMax
  RayUniform.consAll RayUniform.extendAll RayUniform.allWords LocalStar.VertexRay.prefixRays
  TreeR.repDiag TreeR.repMod TreeR.repSeq TreeR.repLimit TreeR.bumpVal TreeR.bump
  TreeR.translateChart TreeR.negChart TreeR.prodTopology LocalStar.Task30Tests.u1
  LocalStar.Task30Tests.d0 LocalStar.Task30Tests.d1 LocalStar.Task30Tests.four
  LocalStar.Task30Tests.h0 LocalStar.Task30Tests.h1 LocalStar.Task30Tests.evec

-- Task 31: metric completion of the barycentric space: Cauchy data, completion, infinite support, real coefficients, topology, local obstructions -- every Task 31 declaration (generated by tools/gen_task31_lists.py)
#local_star_require
  LocalStar.RBound.mkR_le_ofQ LocalStar.RBound.ofQ_le_mkR LocalStar.RBound.mkR_le_mkR
  LocalStar.RBound.zero_le_mkR LocalStar.RBound.eq_zero_of_le_eps LocalStar.RBound.exists_margin
  LocalStar.RBound.add_le_ofQ_add LocalStar.RBound.add_lt_ofQ_add LocalStar.RBound.le_eps_of_halves
  LocalStar.SComplex.bdistE_self LocalStar.SComplex.bdistE_symm LocalStar.SComplex.bdistE_nonneg
  LocalStar.SComplex.bdistE_triangle LocalStar.SComplex.bdistE_sub_le_one
  LocalStar.SComplex.bdistE_sub_le LocalStar.SComplex.baryCEquiv_refl
  LocalStar.SComplex.baryCEquiv_symm LocalStar.SComplex.baryCEquiv_trans
  LocalStar.SComplex.baryCEquiv_of_seq_eq LocalStar.SComplex.eq_zero_of_le_all_eps
  LocalStar.SComplex.constB_equiv_iff LocalStar.SComplex.distSeq_resp
  LocalStar.SComplex.mk_eq_of_seq_eq LocalStar.SComplex.mk_sound LocalStar.SComplex.exists_rep
  LocalStar.SComplex.completedDist_mk LocalStar.SComplex.completedDist_symm
  LocalStar.SComplex.completedDist_nonneg LocalStar.SComplex.completedDist_triangle
  LocalStar.SComplex.completedDist_self LocalStar.SComplex.baryCEquiv_of_dist_zero
  LocalStar.SComplex.completedDist_eq_zero_iff LocalStar.SComplex.completion_mk_eq_iff
  LocalStar.SComplex.completedDist_embed LocalStar.SComplex.completedDist_vertex
  LocalStar.SComplex.embedBary_injective LocalStar.SComplex.embedBary_eq_iff
  LocalStar.SComplex.embed_mk_eqv LocalStar.SComplex.embed_mk_ne
  LocalStar.SComplex.dist_embed_seq_le LocalStar.SComplex.embed_seq_converges
  LocalStar.SComplex.embed_dense LocalStar.SComplex.BaryTower.diagPt_close
  LocalStar.SComplex.BaryTower.three_le LocalStar.SComplex.BaryTower.diag_isMod
  LocalStar.SComplex.BaryTower.tower_converges LocalStar.SComplex.tower_converges'
  LocalStar.SComplex.cconverges_unique LocalStar.SComplex.tower_limit_unique
  LocalStar.SComplex.complete_of_lifting LocalStar.SComplex.cball_mono
  LocalStar.SComplex.mem_cball_self LocalStar.SComplex.cball_open
  LocalStar.SComplex.embed_continuous LocalStar.SComplex.induced_open_iff
  LocalStar.SComplex.embed_dense_open LocalStar.SComplex.separate_of_apart
  LocalStar.SComplex.not_nbhd_indist LocalStar.SComplex.separate_embed
  LocalStar.SComplex.face_embed_isometry LocalStar.SComplex.chainW_add
  LocalStar.SComplex.ecoord_chain_one LocalStar.SComplex.depth_le_appL
  LocalStar.SComplex.depth_le_of_mem_sufs LocalStar.SComplex.ecoord_zero_of_depth_lt
  LocalStar.SComplex.ecoord_nonneg LocalStar.SComplex.ecoord_le_one LocalStar.SComplex.realize_root
  LocalStar.SComplex.realize_nonneg LocalStar.SComplex.realize_le_one
  LocalStar.SComplex.mix_sub_point LocalStar.SComplex.bdist_mix_le LocalStar.SComplex.sumL_le_bdist
  LocalStar.SComplex.infW_nonneg LocalStar.SComplex.infW_pos LocalStar.SComplex.infW_le_one
  LocalStar.SComplex.infPt_succ LocalStar.SComplex.infPt_coef_deep LocalStar.SComplex.convex_le
  LocalStar.SComplex.succ_eq_cons LocalStar.SComplex.bdist_root_chain
  LocalStar.SComplex.infPt_dist_root LocalStar.SComplex.infPt_step_le
  LocalStar.SComplex.infPt_tail_le LocalStar.SComplex.sub_eps_le LocalStar.SComplex.infPt_le_of_le
  LocalStar.SComplex.infPt_isMod LocalStar.SComplex.ecoord_chain_le
  LocalStar.SComplex.realize_infPt_succ LocalStar.SComplex.infPt_coord_lower
  LocalStar.SComplex.infPt_coord_lower' LocalStar.SComplex.realize_deep_zero
  LocalStar.SComplex.infPt_far LocalStar.SComplex.infPt_no_limit LocalStar.SComplex.rayW_nonneg
  LocalStar.SComplex.rayW_le_one LocalStar.SComplex.rayPt_dist_root
  LocalStar.SComplex.realize_rayPt LocalStar.SComplex.mem_rangeW LocalStar.SComplex.nodup_rangeW
  LocalStar.SComplex.sumL_rangeW_const LocalStar.SComplex.rayPt_separated_le
  LocalStar.SComplex.rayPt_separated LocalStar.SComplex.pigeonhole_treeN
  LocalStar.SComplex.rayPt_mem_ball LocalStar.SComplex.rayPt_index_eq
  LocalStar.SComplex.ball_not_totallyBounded LocalStar.SComplex.sumRL_congr
  LocalStar.SComplex.sumRL_ofQ LocalStar.SComplex.abs_abs_sub_le LocalStar.SComplex.absR_ofQ
  LocalStar.SComplex.toReal_coef LocalStar.SComplex.toReal_eqv_iff
  LocalStar.SComplex.toReal_mix_coef LocalStar.SComplex.realizeR_toReal
  LocalStar.SComplex.realizeR_vanish LocalStar.SComplex.realDist_toReal
  LocalStar.SComplex.realizeE_mk LocalStar.SComplex.abs_realizeE_sub_le
  LocalStar.SComplex.coordC_mk LocalStar.SComplex.coordC_embed LocalStar.SComplex.coordC_le_add
  LocalStar.SComplex.realizeE_nonneg LocalStar.SComplex.realizeE_le_one
  LocalStar.SComplex.coordC_nonneg LocalStar.SComplex.coordC_le_one LocalStar.SComplex.coordC_root
  LocalStar.SComplex.appL_snoc LocalStar.SComplex.ecoord_child_le
  LocalStar.SComplex.realize_child_le LocalStar.SComplex.coordC_child_le
  LocalStar.SComplex.infPoint_limit LocalStar.SComplex.infPoint_not_embed
  LocalStar.SComplex.embed_not_surjective LocalStar.SComplex.embed_not_surjective_of_pos
  LocalStar.SComplex.baryPtE_zero_unique LocalStar.SComplex.complete_zero
  LocalStar.SComplex.embed_surjective_zero LocalStar.SComplex.complete_zero_subsingleton
  LocalStar.SComplex.embed_surjective_classification LocalStar.SComplex.coordC_infPoint_lower
  LocalStar.SComplex.toReal_coord_compat LocalStar.SComplex.infPoint_no_finite_real
  LocalStar.SComplex.infPoint_infinite_support LocalStar.SComplex.ProperExamples.test_b0_single
  LocalStar.SComplex.ProperExamples.test_b0_root
  LocalStar.SComplex.ProperExamples.test_b1_root_excluded
  LocalStar.SComplex.ProperExamples.test_b1_proper LocalStar.SComplex.ProperExamples.test_b2_proper
  LocalStar.SComplex.ProperExamples.test_b4_proper
  LocalStar.SComplex.ProperExamples.test_b4_classification
  LocalStar.SComplex.ProperExamples.test_b1_first_coordinate
  LocalStar.SComplex.ProperExamples.test_b2_vertex_not_real_rep
  LocalStar.SComplex.metricE_open_weakE_open LocalStar.SComplex.weightedUE_weakOpen
  LocalStar.SComplex.weightedUE_not_metric_open LocalStar.SComplex.weakE_strictly_finer
  LocalStar.SComplex.completion_trace_ne_weak LocalStar.SComplex.compact_totallyBoundedE
  LocalStar.SComplex.totallyBoundedE_mono LocalStar.SComplex.not_locallyCompact_root
  LocalStar.SComplex.compact_totallyBoundedC LocalStar.SComplex.rayC_mem_cball
  LocalStar.SComplex.rayC_separated LocalStar.SComplex.rayC_index_eq
  LocalStar.SComplex.cball_not_totallyBounded LocalStar.SComplex.not_locallyCompact_completion_root
  LocalStar.SComplex.locallyCompact_of_chart LocalStar.SComplex.no_chart_at_root_completion
  LocalStar.SComplex.no_chart_at_root_rational LocalStar.SComplex.completion_local_dim
  LocalStar.SComplex.LocalExamples.test_b1_not_locallyCompact
  LocalStar.SComplex.LocalExamples.test_b2_not_locallyCompact
  LocalStar.SComplex.LocalExamples.test_b4_not_locallyCompact
  LocalStar.SComplex.LocalExamples.test_b4_rational_not_locallyCompact
  LocalStar.SComplex.LocalExamples.test_b4_weak_strict
  LocalStar.SComplex.LocalExamples.test_b4_no_chart
  LocalStar.SComplex.LocalExamples.test_b4_local_dim
  LocalStar.SComplex.Task31Tests.test_b1_completed_root_child
  LocalStar.SComplex.Task31Tests.test_b2_completed_parent_child
  LocalStar.SComplex.Task31Tests.test_b2_completed_siblings
  LocalStar.SComplex.Task31Tests.test_b4_completed_siblings
  LocalStar.SComplex.Task31Tests.test_b4_embed_distinct
  LocalStar.SComplex.Task31Tests.test_b2_witnesses_one_point
  LocalStar.SComplex.Task31Tests.test_b1_first_step
  LocalStar.SComplex.Task31Tests.test_b1_first_step_pos
  LocalStar.SComplex.Task31Tests.test_b1_nonconstant
  LocalStar.SComplex.Task31Tests.test_b1_tower_limit
  LocalStar.SComplex.Task31Tests.test_b1_root_not_limit
  LocalStar.SComplex.Task31Tests.test_b4_far_from_vertex
  LocalStar.SComplex.Task31Tests.test_b2_real_siblings
  LocalStar.SComplex.Task31Tests.test_b1_ball_not_totallyBounded
  LocalStar.SComplex.Task31Tests.test_b4_ball_not_totallyBounded
  LocalStar.SComplex.Task31Tests.test_b2_separated_pair LocalStar.SComplex.BaryModulus
  LocalStar.SComplex.BaryCSeq LocalStar.SComplex.BaryCEquiv LocalStar.SComplex.constB
  LocalStar.SComplex.distSeq LocalStar.SComplex.BaryComplete LocalStar.SComplex.BaryComplete.mk
  LocalStar.SComplex.embedBary LocalStar.SComplex.completedDist LocalStar.SComplex.BaryTower
  LocalStar.SComplex.BaryTower.diagPt LocalStar.SComplex.BaryTower.diag
  LocalStar.SComplex.BaryTower.limit LocalStar.SComplex.CConverges LocalStar.SComplex.CCauchyMod
  LocalStar.SComplex.BaryLifting LocalStar.SComplex.CBall LocalStar.SComplex.COpen
  LocalStar.SComplex.completionTopology LocalStar.SComplex.infW LocalStar.SComplex.infPt
  LocalStar.SComplex.rayW LocalStar.SComplex.rayPt LocalStar.SComplex.rangeW
  LocalStar.SComplex.TotallyBoundedE LocalStar.SComplex.sumRL LocalStar.SComplex.absSeq
  LocalStar.SComplex.absR LocalStar.SComplex.BaryPtR LocalStar.SComplex.BaryPtR.Eqv
  LocalStar.SComplex.toReal LocalStar.SComplex.realizeR LocalStar.SComplex.realCarrier
  LocalStar.SComplex.realDist LocalStar.SComplex.realizeE LocalStar.SComplex.coordSeq
  LocalStar.SComplex.coordC LocalStar.SComplex.infSeq LocalStar.SComplex.infPoint
  LocalStar.SComplex.weakTopologyE LocalStar.SComplex.WeightedUE LocalStar.SComplex.TotallyBoundedC
  LocalStar.SComplex.rayC LocalStar.SComplex.StronglyLocallyCompact
  LocalStar.SComplex.Task31Tests.seqB1 LocalStar.SComplex.Task31Tests.towerB1

-- Task 32A: finite edge-flow foundations of the barycentric space -- every Task 32A declaration (generated by tools/gen_task32a_lists.py)
#local_star_require
  LocalStar.SComplex.flow_depth_le_appL LocalStar.SComplex.flow_depth_le_of_mem_sufs
  LocalStar.SComplex.flow_ecoord_zero_of_depth_lt LocalStar.SComplex.flow_ecoord_nonneg
  LocalStar.SComplex.flow_realize_root LocalStar.SComplex.flow_realize_nonneg
  LocalStar.SComplex.flow_sub_eps_le LocalStar.SComplex.mem_shellL LocalStar.SComplex.nodup_shellL
  LocalStar.SComplex.nonempty_of_level LocalStar.SComplex.bool_and_right
  LocalStar.SComplex.bool_and_left LocalStar.SComplex.bool_and_false
  LocalStar.SComplex.eq_chainW_of_onRay LocalStar.SComplex.onRay_of_appL
  LocalStar.SComplex.onRay_cons_of_false LocalStar.SComplex.onRay_false_of_level
  LocalStar.SComplex.onRay_chainW LocalStar.SComplex.ecoord_cons_split
  LocalStar.SComplex.sumC_pt_cons LocalStar.SComplex.ecoord_flow
  LocalStar.SComplex.ecoord_root_flow LocalStar.SComplex.coef_ind_dedup
  LocalStar.SComplex.realize_flow LocalStar.SComplex.realize_root_flow
  LocalStar.SComplex.realize_root_zero LocalStar.SComplex.realize_child_sum_le
  LocalStar.SComplex.realize_root_sum_le LocalStar.SComplex.weightQ_nonneg
  LocalStar.SComplex.weightQ_add_child LocalStar.SComplex.childQ_nonneg
  LocalStar.SComplex.nonempty_of_levelQ LocalStar.SComplex.sumL_levelL_succ
  LocalStar.SComplex.mass_identityQ LocalStar.SComplex.weightQ_flowOfPt
  LocalStar.SComplex.truncCoef_lt LocalStar.SComplex.truncCoef_eq LocalStar.SComplex.truncCoef_gt
  LocalStar.SComplex.truncCoef_nonneg LocalStar.SComplex.truncCoef_vanish
  LocalStar.SComplex.truncCoef_total LocalStar.SComplex.truncPt_coef
  LocalStar.SComplex.realize_trunc_deep LocalStar.SComplex.depth_pos_of_ne
  LocalStar.SComplex.realize_trunc_aux LocalStar.SComplex.realize_trunc_le
  LocalStar.SComplex.realize_trunc LocalStar.SComplex.realize_trunc_of_finite
  LocalStar.SComplex.realize_deep_of_supp LocalStar.SComplex.trunc_flowOfPt
  LocalStar.SComplex.sumL_ballL_add LocalStar.SComplex.trunc_dist LocalStar.SComplex.trunc_cauchy
  LocalStar.SComplex.firstMoment_eqv LocalStar.SComplex.sumL_shell_ecoord
  LocalStar.SComplex.first_moment LocalStar.SComplex.supp_depth_bound
  LocalStar.SComplex.bdist_root_eq_firstMoment LocalStar.SComplex.childQ_geo
  LocalStar.SComplex.geoFn_chain LocalStar.SComplex.geo_level LocalStar.SComplex.geo_shell
  LocalStar.SComplex.geo_tailMod LocalStar.SComplex.geo_weight_chain
  LocalStar.SComplex.geo_weight_root LocalStar.SComplex.inSubtree_iff
  LocalStar.SComplex.realize_eq_subtree_mass LocalStar.SComplex.realize_eq_subtree_mass_of_witness
  LocalStar.SComplex.realize_child_sum_nonneg LocalStar.SComplex.realize_out_bounds
  LocalStar.SComplex.realize_flow_eqv LocalStar.SComplex.realize_root_flow_eqv
  LocalStar.SComplex.flowOfPt_eqv LocalStar.SComplex.levelL_nodup_complete
  LocalStar.SComplex.levelQ_enum_indep LocalStar.SComplex.levelQ_succ
  LocalStar.SComplex.RatFlow.out_le LocalStar.SComplex.levelQ_nonneg
  LocalStar.SComplex.levelQ_succ_le LocalStar.SComplex.levelQ_one_le
  LocalStar.SComplex.levelQ_le_one LocalStar.SComplex.realize_level_conservation
  LocalStar.SComplex.realize_mass_telescope LocalStar.SComplex.realize_shell_mass
  LocalStar.SComplex.realize_level_bounds LocalStar.SComplex.truncPt_zero_eqv
  LocalStar.SComplex.truncPt_props LocalStar.SComplex.trunc_dist_of_le
  LocalStar.SComplex.trunc_stable_of_finite LocalStar.SComplex.ratFlowPoint_mod_indep
  LocalStar.SComplex.trunc_converges LocalStar.SComplex.ratTailMod_of_finite
  LocalStar.SComplex.ratFlowPoint_of_finite LocalStar.SComplex.ratFlowPoint_flowOfPt
  LocalStar.SComplex.geoPoint_approx LocalStar.SComplex.Task32ATests.test_b0_root_weight
  LocalStar.SComplex.Task32ATests.test_b0_level_one
  LocalStar.SComplex.Task32ATests.test_b1_chain_coords
  LocalStar.SComplex.Task32ATests.test_b1_chain_outflow
  LocalStar.SComplex.Task32ATests.test_b1_chain_trunc_one
  LocalStar.SComplex.Task32ATests.half_complement LocalStar.SComplex.Task32ATests.test_b2_mid_split
  LocalStar.SComplex.Task32ATests.test_b2_mid_root_outflow
  LocalStar.SComplex.Task32ATests.test_b2_first_moment
  LocalStar.SComplex.Task32ATests.test_b2_edge_mass
  LocalStar.SComplex.Task32ATests.test_b4_mix_coef LocalStar.SComplex.Task32ATests.test_b4_mix_edge
  LocalStar.SComplex.Task32ATests.test_b4_strict_outflow
  LocalStar.SComplex.Task32ATests.test_b4_trunc_dist
  LocalStar.SComplex.Task32ATests.test_b4_geo_data
  LocalStar.SComplex.Task32ATests.test_b4_trunc_zero LocalStar.SComplex.shellL
  LocalStar.SComplex.onRay LocalStar.SComplex.childQ LocalStar.SComplex.RatFlow
  LocalStar.SComplex.weightQ LocalStar.SComplex.flowOfPt LocalStar.SComplex.truncCoef
  LocalStar.SComplex.truncPt LocalStar.SComplex.RatTailMod LocalStar.SComplex.firstMoment
  LocalStar.SComplex.geoFn LocalStar.SComplex.geoFlow LocalStar.SComplex.inSubtree
  LocalStar.SComplex.levelQ LocalStar.SComplex.truncCSeq LocalStar.SComplex.ratFlowPoint
  LocalStar.SComplex.geoPoint LocalStar.SComplex.Task32ATests.midB2
  LocalStar.SComplex.Task32ATests.mixB4

-- Task 32B: coordinate recovery, necessary flow conditions and coordinate uniqueness -- every Task 32B declaration (generated by tools/gen_task32b_lists.py)
#local_star_require
  LocalStar.SComplex.coordSeq_trunc_eq LocalStar.SComplex.coordC_ratFlowPoint
  LocalStar.SComplex.coordC_ratFlowPoint_mod_indep LocalStar.SComplex.coordC_ratFlowPoint_root
  LocalStar.SComplex.coordC_ratFlowPoint_flowOfPt LocalStar.SComplex.coordC_geoPoint
  LocalStar.SComplex.coordC_geoPoint_chain LocalStar.SComplex.sumSeqL_seq
  LocalStar.SComplex.sumRL_mkR LocalStar.SComplex.flow_coordC_nonneg
  LocalStar.SComplex.coordC_root_sum_le LocalStar.SComplex.coordC_child_sum_le
  LocalStar.SComplex.coordC_out_sum_nonneg LocalStar.SComplex.zero_le_sub_of_le
  LocalStar.SComplex.vertexDefect_nonneg LocalStar.SComplex.vertexDefect_embed
  LocalStar.SComplex.sumL_realize_le LocalStar.SComplex.sumL_realizeE_le
  LocalStar.SComplex.sumL_abs_realizeE_le LocalStar.SComplex.sum_coordC_le_add
  LocalStar.SComplex.sum_abs_coordC_le LocalStar.SComplex.shellMass_nonneg
  LocalStar.SComplex.shellMass_le_of_rep LocalStar.SComplex.tail_control
  LocalStar.SComplex.tail_control' LocalStar.SComplex.coordTailMod_of_reps
  LocalStar.SComplex.shellMass_ratFlowPoint LocalStar.SComplex.coordTailMod_ratFlowPoint
  LocalStar.SComplex.coordDistN_le LocalStar.SComplex.realize_vanish_shell
  LocalStar.SComplex.add_four_rearrange LocalStar.SComplex.bdist_le_shell_add
  LocalStar.SComplex.completedDist_le_coordDistN LocalStar.SComplex.coordDistN_eq_zero
  LocalStar.SComplex.coordC_injective LocalStar.SComplex.coordC_eq_iff
  LocalStar.SComplex.realizeE_injective LocalStar.SComplex.realize_eq_iff_eqv
  LocalStar.SComplex.RatFlow.ext_fn LocalStar.SComplex.ratFlowPoint_eq_of_fn
  LocalStar.SComplex.fn_eq_of_ratFlowPoint_eq LocalStar.SComplex.ratFlowPoint_eq_iff
  LocalStar.SComplex.Task32BTests.half_complement'
  LocalStar.SComplex.Task32BTests.zero_lt_of_ofQ_pos
  LocalStar.SComplex.Task32BTests.test_b0_root_defect
  LocalStar.SComplex.Task32BTests.test_b0_root_flow_coords
  LocalStar.SComplex.Task32BTests.test_b0_coordinate_injective
  LocalStar.SComplex.Task32BTests.chainB1_supp LocalStar.SComplex.Task32BTests.test_b1_chain_coords
  LocalStar.SComplex.Task32BTests.test_b1_chain_eq_embed
  LocalStar.SComplex.Task32BTests.test_b1_chain_end_defect
  LocalStar.SComplex.Task32BTests.test_b2_split_coords
  LocalStar.SComplex.Task32BTests.test_b2_split_root_defect
  LocalStar.SComplex.Task32BTests.test_b2_L1_bound LocalStar.SComplex.Task32BTests.test_b4_defect
  LocalStar.SComplex.Task32BTests.test_b4_strict_sum
  LocalStar.SComplex.Task32BTests.test_b4_geo_first_second
  LocalStar.SComplex.Task32BTests.test_b4_geo_root
  LocalStar.SComplex.Task32BTests.test_b4_geo_shell
  LocalStar.SComplex.Task32BTests.test_b4_geo_tail
  LocalStar.SComplex.Task32BTests.test_b4_geo_ne_root LocalStar.SComplex.sumSeqL
  LocalStar.SComplex.vertexDefect LocalStar.SComplex.shellMass LocalStar.SComplex.CoordTailMod
  LocalStar.SComplex.coordDistN LocalStar.SComplex.Task32BTests.chainB1
  LocalStar.SComplex.Task32BTests.chainPoint LocalStar.SComplex.Task32BTests.splitB2
  LocalStar.SComplex.Task32BTests.mixB4c

-- Task 32C: constructive reconstruction of real edge flows -- every Task 32C declaration (generated by tools/gen_task32c_lists.py)
#local_star_require
  LocalStar.SComplex.sumRL_nil LocalStar.SComplex.sumRL_cons LocalStar.SComplex.sumRL_add
  LocalStar.SComplex.sumRL_neg LocalStar.SComplex.sumRL_mul_left LocalStar.SComplex.sumRL_appL
  LocalStar.SComplex.sumRL_bindL LocalStar.SComplex.sumRL_eq_zero LocalStar.SComplex.sumRL_le
  LocalStar.SComplex.sumRL_nonneg LocalStar.SComplex.sumRL_swap LocalStar.SComplex.sumRL_single
  LocalStar.SComplex.sumRL_pt LocalStar.SComplex.sumRL_pt_mem LocalStar.SComplex.sumRL_sub_carrier
  LocalStar.SComplex.sumRL_perm LocalStar.SComplex.sumRL_le_carrier
  LocalStar.SComplex.sumRL_le_of_subset LocalStar.SComplex.absR_mk LocalStar.SComplex.absR_nonneg
  LocalStar.SComplex.le_absR LocalStar.SComplex.neg_le_absR LocalStar.SComplex.absR_add_le
  LocalStar.SComplex.absR_neg LocalStar.SComplex.absR_sub_comm LocalStar.SComplex.absR_mul_ofQ
  LocalStar.SComplex.absR_of_nonneg LocalStar.SComplex.absR_zero
  LocalStar.SComplex.real_le_add_of_sub_le LocalStar.SComplex.real_sub_nonneg
  LocalStar.SComplex.real_sub_le_of_le_add LocalStar.SComplex.le_of_absR_sub_le
  LocalStar.SComplex.ge_of_absR_sub_le LocalStar.SComplex.absR_sub_le_of_between
  LocalStar.SComplex.absR_sub_triangle LocalStar.SComplex.exists_rat_below
  LocalStar.SComplex.exists_fun_on_list LocalStar.SComplex.real_add_nonneg
  LocalStar.SComplex.real_mul_nonneg LocalStar.SComplex.childR_nonneg
  LocalStar.SComplex.weightR_nonneg LocalStar.SComplex.weightR_add_child
  LocalStar.SComplex.weightR_root_add LocalStar.SComplex.sumRL_mapL LocalStar.SComplex.sumRL_kids
  LocalStar.SComplex.sumRL_levelL_succ LocalStar.SComplex.realMass_identity
  LocalStar.SComplex.realMass_telescope LocalStar.SComplex.realLevel_conservation
  LocalStar.SComplex.levelR_nonneg LocalStar.SComplex.levelR_succ_le
  LocalStar.SComplex.levelR_one_le LocalStar.SComplex.levelR_le_one
  LocalStar.SComplex.realShell_nonneg LocalStar.SComplex.realTailCond_of_mod
  LocalStar.SComplex.realShell_one LocalStar.SComplex.realTail_level_small
  LocalStar.SComplex.realTail_weight_mass LocalStar.SComplex.coefRealize_flow
  LocalStar.SComplex.coefRealize_root_flow LocalStar.SComplex.coefRealize_root
  LocalStar.SComplex.coefRealize_nonneg LocalStar.SComplex.coefRealize_deep
  LocalStar.SComplex.truncCoefR_lt LocalStar.SComplex.truncCoefR_eq
  LocalStar.SComplex.truncCoefR_gt LocalStar.SComplex.truncCoefR_level
  LocalStar.SComplex.truncCoefR_zero_root LocalStar.SComplex.truncCoefR_nonneg
  LocalStar.SComplex.truncCoefR_vanish LocalStar.SComplex.truncCoefR_total
  LocalStar.SComplex.truncRealize_flow LocalStar.SComplex.truncRealize_deep
  LocalStar.SComplex.truncRealize_root LocalStar.SComplex.truncRealize_aux
  LocalStar.SComplex.truncRealize_le LocalStar.SComplex.real_le_of_eq
  LocalStar.SComplex.absR_sumRL_le LocalStar.SComplex.sumL_sufs_ecoord
  LocalStar.SComplex.sumRL_ecoord_le LocalStar.SComplex.sumRL_deep_le
  LocalStar.SComplex.exists_rat_simplex_approx LocalStar.SComplex.approx_pointwise
  LocalStar.SComplex.approx_precision LocalStar.SComplex.realFlow_rat_approx
  LocalStar.SComplex.realFlow_rat_dense LocalStar.SComplex.ind_memB_mul
  LocalStar.SComplex.real_le_of_eq_add LocalStar.SComplex.weightR_coefRealize
  LocalStar.SComplex.coefRealize_tailMod LocalStar.SComplex.truncCoefR_coefRealize
  LocalStar.SComplex.truncR_coef LocalStar.SComplex.truncR_support LocalStar.SComplex.truncR_nonneg
  LocalStar.SComplex.truncR_total LocalStar.SComplex.truncR_zero_root
  LocalStar.SComplex.realizeR_truncR LocalStar.SComplex.realizeR_truncR_le
  LocalStar.SComplex.realizeR_truncR_deep LocalStar.SComplex.mem_appL_comm
  LocalStar.SComplex.realDist_symm LocalStar.SComplex.realDist_truncR
  LocalStar.SComplex.realDist_truncR_le_of_mod LocalStar.SComplex.baryPtR_rat_dense
  LocalStar.SComplex.Task32CTruncTests.test_trunc_zero_mass
  LocalStar.SComplex.Task32CTruncTests.test_trunc_self
  LocalStar.SComplex.Task32CTruncTests.test_trunc_step LocalStar.SComplex.flow_coordC_root
  LocalStar.SComplex.flowOfC_fn LocalStar.SComplex.realShell_coordC
  LocalStar.SComplex.realTailCond_coordC LocalStar.SComplex.realTailMod_coordC_iff
  LocalStar.SComplex.weightR_coordC LocalStar.SComplex.RatFlow.toRealFlow_fn
  LocalStar.SComplex.realTailMod_of_ratTailMod LocalStar.SComplex.weightR_toRealFlow
  LocalStar.SComplex.tracked_coord LocalStar.SComplex.tracked_bdistE_le
  LocalStar.SComplex.tracked_isMod LocalStar.SComplex.tracked_converges
  LocalStar.SComplex.coordC_reconstructTracked LocalStar.SComplex.reconstructTracked_indep
  LocalStar.SComplex.reconstructTracked_eq_mk LocalStar.SComplex.tracked_reindex
  LocalStar.SComplex.reconstructTracked_reindex LocalStar.SComplex.coordC_reconstructTracked_root
  LocalStar.SComplex.tracked_of_rep LocalStar.SComplex.tracked_exists_of_point
  LocalStar.SComplex.coordC_image_iff LocalStar.SComplex.tracked_exists_unique
  LocalStar.SComplex.reconstructTracked_of_rep LocalStar.SComplex.reconstructTracked_ratFlow
  LocalStar.SComplex.coordC_ratFlowPoint_fn LocalStar.SComplex.tracked_ratFlow
  LocalStar.SComplex.completion_point_flow LocalStar.SComplex.realFlow_of_tracked
  LocalStar.SComplex.realTailCond_of_tracked LocalStar.SComplex.realFlow_tracked_point
  LocalStar.SComplex.realFlow_approx_each LocalStar.SComplex.realFlow_surj_of_choice
  LocalStar.SComplex.realFlow_image_iff_tail_of_choice LocalStar.SComplex.realFlowOfPtR_fn
  LocalStar.SComplex.vanish_dedup LocalStar.SComplex.realFlowOfPtR_tailMod
  LocalStar.SComplex.realFlowOfPtR_deep LocalStar.SComplex.weightR_realFlowOfPtR
  LocalStar.SComplex.truncCoefR_realFlowOfPtR LocalStar.SComplex.realFlowOfPtR_toReal
  LocalStar.SComplex.realTailCond_ofPtR LocalStar.SComplex.embedR_of_choice
  LocalStar.SComplex.embedR_of_tracked LocalStar.SComplex.tracked_const
  LocalStar.SComplex.reconstructTracked_const LocalStar.SComplex.rayInd_nonneg
  LocalStar.SComplex.childQ_rayFn LocalStar.SComplex.weightR_rayFlow
  LocalStar.SComplex.levelR_rayFlow LocalStar.SComplex.not_realTailCond_rayFlow
  LocalStar.SComplex.rayFlow_not_point LocalStar.SComplex.rayFlow_not_tracked
  LocalStar.SComplex.Task32CTests.test_E1_flow LocalStar.SComplex.Task32CTests.test_E1_coords
  LocalStar.SComplex.Task32CTests.test_E1_unique LocalStar.SComplex.Task32CTests.test_E1_weight
  LocalStar.SComplex.Task32CTests.test_E2_coords LocalStar.SComplex.Task32CTests.test_E2_weight
  LocalStar.SComplex.Task32CTests.test_E3_coords LocalStar.SComplex.Task32CTests.test_E3_pos
  LocalStar.SComplex.Task32CTests.test_E4_defect LocalStar.SComplex.Task32CTests.test_E4_weight
  LocalStar.SComplex.Task32CTests.test_E5_point LocalStar.SComplex.Task32CTests.test_E5_coord
  LocalStar.SComplex.Task32CTests.test_E6_values LocalStar.SComplex.Task32CTests.test_E6_no_tail
  LocalStar.SComplex.Task32CTests.test_E6_not_point LocalStar.SComplex.childR
  LocalStar.SComplex.RealFlow LocalStar.SComplex.weightR LocalStar.SComplex.levelR
  LocalStar.SComplex.realShell LocalStar.SComplex.RealTailCond LocalStar.SComplex.RealTailMod
  LocalStar.SComplex.coefRealize LocalStar.SComplex.truncCoefR LocalStar.SComplex.truncRealize
  LocalStar.SComplex.coefFlow LocalStar.SComplex.truncR LocalStar.SComplex.flowOfC
  LocalStar.SComplex.RatFlow.toRealFlow LocalStar.SComplex.approxErr
  LocalStar.SComplex.TrackedRealApprox LocalStar.SComplex.trackedCSeq
  LocalStar.SComplex.reconstructTracked LocalStar.SComplex.BaryChoice
  LocalStar.SComplex.realFlowOfPtR LocalStar.SComplex.rayInd LocalStar.SComplex.rayFn
  LocalStar.SComplex.rayFlow LocalStar.SComplex.Task32CTests.rootE0

-- Task 32D: approximation selection and reduction to ChoiceNN -- every Task 32D declaration (generated by tools/gen_task32d_lists.py)
#local_star_require
  LocalStar.SComplex.choiceNN_iff LocalStar.SComplex.choiceInto_of_surj
  LocalStar.SComplex.choiceInto_of_decoder LocalStar.SComplex.choice_of_decoder
  LocalStar.SComplex.decListO_stable LocalStar.SComplex.decList_surj
  LocalStar.SComplex.decChild_idx LocalStar.SComplex.decChild_surj LocalStar.SComplex.decWord_surj
  LocalStar.SComplex.decWord_encWord LocalStar.SComplex.decZ_surj LocalStar.SComplex.decFrac_surj
  LocalStar.SComplex.decQ_surj LocalStar.SComplex.decPair_surj LocalStar.SComplex.decCoefList_surj
  LocalStar.SComplex.lookupQ_vanish LocalStar.SComplex.lookupQ_map_mem
  LocalStar.SComplex.lookupQ_map_not_mem LocalStar.SComplex.lookupQ_nonneg
  LocalStar.SComplex.eq_one_of_eqOneB LocalStar.SComplex.eqOneB_one
  LocalStar.SComplex.ptOfCode_coef_of_valid LocalStar.SComplex.ptOfCode_of_invalid
  LocalStar.SComplex.lookupQ_codeList LocalStar.SComplex.nonnegB_map
  LocalStar.SComplex.validB_codeList LocalStar.SComplex.ptOfCode_codeList
  LocalStar.SComplex.baryDecode_surj LocalStar.SComplex.baryChoice_iff
  LocalStar.SComplex.baryChoice_of_choiceNN LocalStar.SComplex.ratSimplexFn_vanish
  LocalStar.SComplex.lowDeficit_real LocalStar.SComplex.lowDiff_nonneg
  LocalStar.SComplex.lowDeficit_nonneg LocalStar.SComplex.lowDeficit_le
  LocalStar.SComplex.ratSimplexFn_nonneg LocalStar.SComplex.ratSimplexFn_total
  LocalStar.SComplex.ratSimplexPt_err LocalStar.SComplex.ratVal_close LocalStar.SComplex.lowQ_spec
  LocalStar.SComplex.mkR_repSumSeq LocalStar.SComplex.mkR_childSeq LocalStar.SComplex.mkR_weightSeq
  LocalStar.SComplex.mkR_truncCoefSeq LocalStar.SComplex.truncLow_spec
  LocalStar.SComplex.truncLow_nonneg LocalStar.SComplex.root_mem_ballL
  LocalStar.SComplex.repApproxPt_vanish LocalStar.SComplex.repApproxPt_coef_err
  LocalStar.SComplex.repApproxPt_err LocalStar.SComplex.repApproxSeq_err
  LocalStar.SComplex.repApproxPt_total LocalStar.SComplex.realFlow_surj_of_choiceNN
  LocalStar.SComplex.realFlow_image_iff_tail_of_choiceNN
  LocalStar.SComplex.realFlow_exists_unique_of_choiceNN
  LocalStar.SComplex.tracked_exists_of_choiceNN LocalStar.SComplex.embedR_of_choiceNN
  LocalStar.SComplex.trackedRealApprox_rep LocalStar.SComplex.coordC_reconstructRep
  LocalStar.SComplex.reconstructRep_unique LocalStar.SComplex.reconstructRep_indep
  LocalStar.SComplex.realFlow_point_of_rep LocalStar.SComplex.reconstructRep_ratFlow
  LocalStar.SComplex.realize_beyond_zero LocalStar.SComplex.tailMod_of_choiceNN
  LocalStar.SComplex.realFlow_point_of_nonempty_rep
  LocalStar.SComplex.realFlow_point_of_rep_choiceNN LocalStar.SComplex.realFlowRep_of_lifting
  LocalStar.SComplex.realFlow_surj_of_lifting_choiceNN
  LocalStar.SComplex.Task32DTests.test_decode_zero LocalStar.SComplex.Task32DTests.test_b0_word
  LocalStar.SComplex.Task32DTests.test_b0_child LocalStar.SComplex.Task32DTests.test_b1_word
  LocalStar.SComplex.Task32DTests.test_b2_word LocalStar.SComplex.Task32DTests.test_b4_word
  LocalStar.SComplex.Task32DTests.test_b4_child_reject
  LocalStar.SComplex.Task32DTests.test_b4_encode_word
  LocalStar.SComplex.Task32DTests.test_root_word LocalStar.SComplex.Task32DTests.test_decode_half
  LocalStar.SComplex.Task32DTests.test_b2_split_code
  LocalStar.SComplex.Task32DTests.threeList_total LocalStar.SComplex.Task32DTests.threeList_valid
  LocalStar.SComplex.Task32DTests.test_b4_three_coefs
  LocalStar.SComplex.Task32DTests.test_b4_three_decoded
  LocalStar.SComplex.Task32DTests.test_b2_support_witness
  LocalStar.SComplex.Task32DTests.depth_chainWord LocalStar.SComplex.Task32DTests.test_choice_words
  LocalStar.SComplex.Task32DTests.test_choice_approx
  LocalStar.SComplex.Task32DTests.test_baryChoice_arities
  LocalStar.SComplex.Task32DTests.test_b1_surj LocalStar.SComplex.Task32DTests.geoR_tail
  LocalStar.SComplex.Task32DTests.test_geo_mass LocalStar.SComplex.Task32DTests.test_geo_nonneg
  LocalStar.SComplex.Task32DTests.test_geo_error LocalStar.SComplex.Task32DTests.test_geo_error_pos
  LocalStar.SComplex.Task32DTests.test_geo_reconstruct
  LocalStar.SComplex.Task32DTests.test_geo_coord
  LocalStar.SComplex.Task32DTests.test_b2_split_reconstruct LocalStar.SComplex.ChoiceInto
  LocalStar.SComplex.optCons LocalStar.SComplex.decListO LocalStar.SComplex.decList
  LocalStar.SComplex.decChild LocalStar.SComplex.decWord LocalStar.SComplex.encWord
  LocalStar.SComplex.decZ LocalStar.SComplex.decFrac LocalStar.SComplex.decQ
  LocalStar.SComplex.decPair LocalStar.SComplex.decCoefList LocalStar.SComplex.lookupQ
  LocalStar.SComplex.codeFinPot LocalStar.SComplex.nonnegB LocalStar.SComplex.eqOneB
  LocalStar.SComplex.validB LocalStar.SComplex.ptOfCode LocalStar.SComplex.baryDecode
  LocalStar.SComplex.codeList LocalStar.SComplex.BaryChoice LocalStar.SComplex.LowerApprox
  LocalStar.SComplex.lowDeficit LocalStar.SComplex.ratSimplexFn LocalStar.SComplex.ratSimplexPt
  LocalStar.SComplex.ratVal LocalStar.SComplex.lowQ LocalStar.SComplex.RealFlowRep
  LocalStar.SComplex.repSumSeq LocalStar.SComplex.childSeq LocalStar.SComplex.weightSeq
  LocalStar.SComplex.truncCoefSeq LocalStar.SComplex.coefPrec LocalStar.SComplex.truncLow
  LocalStar.SComplex.repApproxPt LocalStar.SComplex.repApproxSeq LocalStar.SComplex.repTracked
  LocalStar.SComplex.reconstructRep LocalStar.SComplex.ratFlowRep
  LocalStar.SComplex.Task32DTests.threeList LocalStar.SComplex.Task32DTests.rootWide
  LocalStar.SComplex.Task32DTests.chainWord LocalStar.SComplex.Task32DTests.geoR

-- Task 32E: isometric characterization of the completed barycentric flow geometry -- every Task 32E declaration (generated by tools/gen_task32e_lists.py)
#local_star_require
  LocalStar.SComplex.realFlow_ext LocalStar.SComplex.summableRealFlow_ext
  LocalStar.SComplex.flowDistN_nonneg LocalStar.SComplex.flowDistN_symm
  LocalStar.SComplex.flowDistN_self LocalStar.SComplex.flowDistN_triangle
  LocalStar.SComplex.shellL_zero_mono LocalStar.SComplex.flowDistN_mono
  LocalStar.SComplex.dyadicSupLimit_le LocalStar.SComplex.dyadicSupLimit_unique
  LocalStar.SComplex.flowL1Distance_iff_dyadic LocalStar.SComplex.flowL1Distance_le_add_eps
  LocalStar.SComplex.flowL1Distance_unique LocalStar.SComplex.flowL1Distance_nonneg
  LocalStar.SComplex.flowL1Distance_symm LocalStar.SComplex.flowL1Distance_self
  LocalStar.SComplex.flowL1Distance_triangle LocalStar.SComplex.absR_le_flowDistN
  LocalStar.SComplex.absR_le_of_flowL1Distance LocalStar.SComplex.flowL1Distance_zero_coord
  LocalStar.SComplex.flowL1Distance_of_eq LocalStar.SComplex.toSummableFlow_fn
  LocalStar.SComplex.toSummableFlow_val LocalStar.SComplex.toSummableFlow_tail
  LocalStar.SComplex.toSummableFlow_injective LocalStar.SComplex.toSummableFlow_eq_iff
  LocalStar.SComplex.toSummableFlow_zero_arity LocalStar.SComplex.baryComplete_zero_arity_eq
  LocalStar.SComplex.toSummableFlow_embed LocalStar.SComplex.toSummableFlow_ratFlowPoint
  LocalStar.SComplex.flowDistN_coordC LocalStar.SComplex.completedDist_flowL1
  LocalStar.SComplex.flowL1Distance_coordC_iff LocalStar.SComplex.toSummableFlow_flowL1
  LocalStar.SComplex.toSummableFlow_flowL1_iff LocalStar.SComplex.flowL1Distance_embed
  LocalStar.SComplex.completedDist_eq_zero_iff_flow
  LocalStar.SComplex.toSummableFlow_surj_of_choiceNN
  LocalStar.SComplex.toSummableFlow_bijective_of_choiceNN
  LocalStar.SComplex.summableFlow_dist_exists_unique_of_choiceNN
  LocalStar.SComplex.summableFlow_dist_iff_of_choiceNN
  LocalStar.SComplex.isometric_characterization_of_choiceNN
  LocalStar.SComplex.toSummableFlow_reconstructRep LocalStar.SComplex.reconstructRep_flowL1
  LocalStar.SComplex.reconstructRep_flowL1_iff LocalStar.SComplex.reconstructRep_flowL1_point
  LocalStar.SComplex.toSummableFlow_point LocalStar.SComplex.trackedFlowDist_flowL1
  LocalStar.SComplex.trackedFlowDist_iff LocalStar.SComplex.trackedFlowDist_indep
  LocalStar.SComplex.trackedFlowDist_nonneg LocalStar.SComplex.trackedFlowDist_symm
  LocalStar.SComplex.trackedFlowDist_self LocalStar.SComplex.trackedFlowDist_triangle
  LocalStar.SComplex.trackedFlowDist_eq_zero_iff LocalStar.SComplex.Task32ETests.test_b0_zero_flow
  LocalStar.SComplex.Task32ETests.test_b0_unique LocalStar.SComplex.Task32ETests.test_b0_self_dist
  LocalStar.SComplex.Task32ETests.test_b1_root_child_dist
  LocalStar.SComplex.Task32ETests.test_b2_siblings_dist
  LocalStar.SComplex.Task32ETests.test_b2_siblings_partial
  LocalStar.SComplex.Task32ETests.test_b4_siblings_dist
  LocalStar.SComplex.Task32ETests.mixB4c_realize_h0
  LocalStar.SComplex.Task32ETests.mixB4c_realize_h1h0
  LocalStar.SComplex.Task32ETests.test_b4_mix_bdist
  LocalStar.SComplex.Task32ETests.test_b4_mix_dist LocalStar.SComplex.Task32ETests.test_geo_flow
  LocalStar.SComplex.Task32ETests.test_geo_root_dist
  LocalStar.SComplex.Task32ETests.test_geo_rep_self
  LocalStar.SComplex.Task32ETests.test_ray_not_summable
  LocalStar.SComplex.Task32ETests.test_b1_dist_choiceNN
  LocalStar.SComplex.Task32ETests.test_bijective_arities LocalStar.SComplex.SummableRealFlow
  LocalStar.SComplex.BijectiveMap LocalStar.SComplex.FlowDistN LocalStar.SComplex.DyadicSupLimit
  LocalStar.SComplex.FlowL1Distance LocalStar.SComplex.toSummableFlow
  LocalStar.SComplex.TrackedSummableFlow LocalStar.SComplex.TrackedSummableFlow.toSummable
  LocalStar.SComplex.TrackedSummableFlow.point LocalStar.SComplex.trackedFlowDist

-- Task 33: global non-local-compactness and manifold obstructions -- every Task 33 declaration (generated by tools/gen_task33_lists.py)
#local_star_require
  LocalStar.SComplex.mix_common_sub LocalStar.SComplex.bdist_mix_common
  LocalStar.SComplex.bdist_mix_le_via LocalStar.SComplex.not_totallyBoundedE_of_separated
  LocalStar.SComplex.not_totallyBoundedC_of_separated LocalStar.SComplex.exists_perturb_scale
  LocalStar.SComplex.perturbPt_dist_le LocalStar.SComplex.perturbPt_separated
  LocalStar.SComplex.perturbPt_not_eqv LocalStar.SComplex.separated_family_in_ball
  LocalStar.SComplex.ballE_not_totallyBounded LocalStar.SComplex.cballE_not_totallyBounded
  LocalStar.SComplex.totallyBoundedC_mono LocalStar.SComplex.open_contains_embedded_ball
  LocalStar.SComplex.not_locallyCompact_completion LocalStar.SComplex.not_locallyCompact_rational
  LocalStar.SComplex.no_chart_completion LocalStar.SComplex.no_chart_rational
  LocalStar.SComplex.no_chart_cover_completion LocalStar.SComplex.baryPtE_zero_arity_eq
  LocalStar.SComplex.locallyCompactAt_of_subsingleton
  LocalStar.SComplex.rational_zero_arity_locallyCompact
  LocalStar.SComplex.Task33Tests.test_b4_affine_scaling
  LocalStar.SComplex.Task33Tests.test_b2_nonroot_family
  LocalStar.SComplex.Task33Tests.test_b4_perturb_separated
  LocalStar.SComplex.Task33Tests.test_b4_nonroot_ball_not_totallyBounded
  LocalStar.SComplex.Task33Tests.test_b4_mixture_cball_not_totallyBounded
  LocalStar.SComplex.Task33Tests.test_b1_nonroot_not_locallyCompact
  LocalStar.SComplex.Task33Tests.test_b2_nonroot_not_locallyCompact
  LocalStar.SComplex.Task33Tests.test_b4_mixture_not_locallyCompact
  LocalStar.SComplex.Task33Tests.test_b4_rational_nonroot_not_locallyCompact
  LocalStar.SComplex.Task33Tests.test_b4_every_point
  LocalStar.SComplex.Task33Tests.test_b2_cauchy_class
  LocalStar.SComplex.Task33Tests.test_b1_tower_limit
  LocalStar.SComplex.Task33Tests.test_b4_infinite_support_point
  LocalStar.SComplex.Task33Tests.test_b4_no_chart_anywhere
  LocalStar.SComplex.Task33Tests.test_b2_no_chart_cover
  LocalStar.SComplex.Task33Tests.test_b0_rational_locallyCompact
  LocalStar.SComplex.completion_zero_arity_locallyCompact
  LocalStar.SComplex.completion_zero_arity_not_nowhere
  LocalStar.SComplex.trackedFlowDist_pseudometric LocalStar.SComplex.trackedFlowQDist_mk
  LocalStar.SComplex.trackedFlowQDist_nonneg LocalStar.SComplex.trackedFlowQDist_symm
  LocalStar.SComplex.trackedFlowQDist_self LocalStar.SComplex.trackedFlowQDist_triangle
  LocalStar.SComplex.trackedFlowQDist_eq_zero_iff LocalStar.SComplex.trackedFlowQDist_metric
  LocalStar.SComplex.Task33ZeroArityTests.test_b0_singleton
  LocalStar.SComplex.Task33ZeroArityTests.test_b0_locallyCompact_root
  LocalStar.SComplex.Task33ZeroArityTests.test_b0_no_child LocalStar.SComplex.perturbPt
  LocalStar.SComplex.Task33Tests.mix4 LocalStar.SComplex.TrackedFlowEqv
  LocalStar.SComplex.TrackedFlowQ LocalStar.SComplex.TrackedFlowQ.mk
  LocalStar.SComplex.trackedFlowQDist

-- Task 34: tracked isometry, intrinsic A4 neighbour shell, algebraic and symmetry gates -- every Task 34 declaration (generated by tools/gen_task34_lists.py)
#local_star_require
  LocalStar.SComplex.TrackedApproxData.coordC_point
  LocalStar.SComplex.TrackedApproxData.point_congr LocalStar.SComplex.TrackedApproxQ.toPoint_mk
  LocalStar.SComplex.TrackedApproxQ.coordC_toPoint_mk
  LocalStar.SComplex.TrackedApproxQ.toPoint_injective
  LocalStar.SComplex.TrackedApproxQ.toPoint_surjective
  LocalStar.SComplex.TrackedApproxQ.toPoint_bijective
  LocalStar.SComplex.TrackedApproxQ.toPoint_ofPoint
  LocalStar.SComplex.TrackedApproxQ.ofPoint_toPoint LocalStar.SComplex.trackedApproxQDist_toPoint
  LocalStar.SComplex.trackedApproxQDist_metric LocalStar.SComplex.trackedApproxQDist_flowL1_iff
  LocalStar.SComplex.trackedApproxQDist_flowL1
  LocalStar.SComplex.trackedApproxQ_isometric_bijection
  LocalStar.SComplex.TrackedFlowQ.coordC_toPoint LocalStar.SComplex.TrackedFlowQ.toPoint_isometry
  LocalStar.SComplex.TrackedFlowQ.toPoint_injective
  LocalStar.SComplex.TrackedFlowQ.toApproxQ_toPoint
  LocalStar.SComplex.TrackedFlowQ.toApproxQ_injective
  LocalStar.SComplex.TrackedFlowQ.toApproxQ_isometry LocalStar.SComplex.TrackedFlowQ.mem_range_iff
  LocalStar.SComplex.TrackedFlowQ.toPoint_surjective_iff
  LocalStar.SComplex.TrackedFlowQ.toApproxQ_surjective_iff
  LocalStar.SComplex.trackedFlowData_of_lifting_choiceNN
  LocalStar.SComplex.TrackedSummableFlow.ofRat_point LocalStar.SComplex.trackedFlowQ_range_embedded
  LocalStar.SComplex.trackedFlowData_at_embedded LocalStar.SComplex.trackedFlowData_zero
  LocalStar.SComplex.trackedFlowQ_toPoint_surjective_zero
  LocalStar.SComplex.trackedFlowQ_range_dense LocalStar.SComplex.Task34ATests.constData_point
  LocalStar.SComplex.Task34ATests.constData_dist
  LocalStar.SComplex.Task34ATests.test_b0_subsingleton LocalStar.SComplex.Task34ATests.test_b1_dist
  LocalStar.SComplex.Task34ATests.test_b2_dist LocalStar.SComplex.Task34ATests.test_b4_dist
  LocalStar.SComplex.Task34ATests.test_geo_surj LocalStar.SComplex.Task34ATests.test_geo_ofPoint
  LocalStar.SComplex.Task34ATests.test_geo_trackedFlow
  LocalStar.SComplex.Task34ATests.test_geo_routes
  LocalStar.SComplex.Task34ATests.test_geo_root_dist
  LocalStar.SComplex.Task34ATests.test_trackedFlowData_arities LocalStar.Shell.shellAddr_eq_uembed
  LocalStar.Shell.shellUV_isNbr LocalStar.Shell.shellUV_injective
  LocalStar.Shell.shellAddr_injective LocalStar.Shell.shell_globalR LocalStar.Shell.shell4_globalR
  LocalStar.Shell.shell_gram LocalStar.Shell.osum_shellZ LocalStar.Shell.shellZ_add
  LocalStar.Shell.shellZ_smul LocalStar.Shell.shellZ_injective LocalStar.Shell.shellZ_of_osum
  LocalStar.Shell.gramQuad_eq LocalStar.Shell.odot_shellZ LocalStar.Shell.gramQuad_measured
  LocalStar.Shell.shellZ_vertex LocalStar.Shell.odot_shellZ_vertex LocalStar.Shell.gramQuad_inS
  LocalStar.Shell.gramQuad_inS_one LocalStar.Shell.gramQuad_one_one LocalStar.Shell.relative_decomp
  LocalStar.Shell.relative_decomp_unique LocalStar.Shell.star_gram
  LocalStar.Shell.star_globalR_center LocalStar.Shell.one_ne_two LocalStar.Shell.shell_isometry_iff
  LocalStar.Shell.L5_cases LocalStar.Shell.cyc5_pow5 LocalStar.Shell.cyc5_order
  LocalStar.Shell.cyc5_injective LocalStar.Shell.cyc5_isometry LocalStar.Shell.cyc5rev_eq
  LocalStar.Shell.cyc5rev_cyc5 LocalStar.Shell.cyc5_cyc5rev LocalStar.Shell.cyc5rev_pow5
  LocalStar.Shell.cyc5rev_ne LocalStar.Shell.cyc5alt_pow5 LocalStar.Shell.cyc5alt_not_power
  LocalStar.Shell.pigeon5 LocalStar.Shell.period5 LocalStar.Shell.fix_parent_order5
  LocalStar.Shell.cyc5_moves_parent LocalStar.Shell.star_dist_one
  LocalStar.Shell.star_isometry_fixes_center LocalStar.Shell.star_isometry_order5
  LocalStar.Shell.alphabet_rootedTreeMap LocalStar.Shell.rootedTreeMap_depth
  LocalStar.Shell.ne_succ_succ LocalStar.Shell.rootedTreeMap_shell_parent
  LocalStar.Shell.cyc5_not_rooted LocalStar.Shell.rooted_order5_trivial LocalStar.Shell.oind_self
  LocalStar.Shell.oind_ne LocalStar.Shell.osum_add LocalStar.Shell.osum_neg
  LocalStar.Shell.odot_oind LocalStar.Shell.odot_rootV LocalStar.Shell.odot_root_root
  LocalStar.Shell.reflectG_root LocalStar.Shell.cox_perm LocalStar.Shell.cox_apply
  LocalStar.Shell.cox_cyc5 LocalStar.Shell.cox_pow5 LocalStar.Shell.cox_order
  LocalStar.Shell.c_sum5 LocalStar.Shell.osum_cox LocalStar.Shell.odot_cox
  LocalStar.Shell.gram_equidistant LocalStar.Shell.shell_gram_any_ref LocalStar.Shell.natCast_succ'
  LocalStar.Shell.shellGram_inverse LocalStar.Shell.c_det_IJ4 LocalStar.Shell.det_IJ4
  LocalStar.Shell.detC4_of LocalStar.Shell.shell_gram_det LocalStar.Shell.shell_gram_pos
  LocalStar.Shell.no_isometry_star_to_shell LocalStar.Shell.shell_gram_ne_star_gram
  LocalStar.Shell.shell_bdistE LocalStar.Shell.shell_bdistE_ne LocalStar.Shell.shell_completedDist
  LocalStar.Shell.two_mul_two LocalStar.Shell.shell_sqPol LocalStar.Shell.shell_sqPol_ne_gram
  LocalStar.Shell.star_sqPol LocalStar.Shell.star_sqPol_ne_gram
  LocalStar.Shell.Task34BTests.test_b0_no_shell LocalStar.Shell.Task34BTests.test_b1_shell
  LocalStar.Shell.Task34BTests.test_b2_shell LocalStar.Shell.Task34BTests.test_b3_shell
  LocalStar.Shell.Task34BTests.test_b4_shell LocalStar.Shell.Task34BTests.test_b4_shell_root_parent
  LocalStar.Shell.Task34BTests.test_b4_other_reference LocalStar.Shell.Task34BTests.test_b4_star
  LocalStar.Shell.Task34BTests.test_b4_metric_vs_gram
  LocalStar.Shell.Task34BTests.test_b4_completion
  LocalStar.Shell.Task34BTests.test_b4_not_isometric LocalStar.Quat.c_assoc LocalStar.Quat.c_norm
  LocalStar.Quat.c_unitL LocalStar.Quat.c_unitR LocalStar.Quat.c_distL LocalStar.Quat.c_distR
  LocalStar.Quat.c_conj LocalStar.Quat.c_conjL LocalStar.Quat.c_anti LocalStar.Quat.c_theta
  LocalStar.Quat.c_e12 LocalStar.Quat.c_e21 LocalStar.Quat.c_naive LocalStar.Quat.c_naive'
  LocalStar.Quat.c_negconj LocalStar.Quat.h4_ext LocalStar.Quat.eqH_of_check
  LocalStar.Quat.hmulS_assoc_defect LocalStar.Quat.normH_defect LocalStar.Quat.hmulS_assoc
  LocalStar.Quat.normH_mul LocalStar.Quat.h2_add LocalStar.Quat.half2 LocalStar.Quat.add_nonneg3
  LocalStar.Quat.c_pc1 LocalStar.Quat.c_pc2 LocalStar.Quat.c_pc3 LocalStar.Quat.pc1_ofP
  LocalStar.Quat.pc2_ofP LocalStar.Quat.pc3_ofP LocalStar.Quat.c_ofa LocalStar.Quat.c_ofb
  LocalStar.Quat.c_ofc LocalStar.Quat.ofP_pc LocalStar.Quat.pc_ext LocalStar.Quat.cx_addT
  LocalStar.Quat.cx_smulT LocalStar.Quat.cx_negT LocalStar.Quat.cx_zeroT LocalStar.Quat.c_lin
  LocalStar.Quat.c_smul LocalStar.Quat.pcAdd LocalStar.Quat.pcSmul LocalStar.Quat.pc1_add
  LocalStar.Quat.pc2_add LocalStar.Quat.pc3_add LocalStar.Quat.pc1_smul LocalStar.Quat.pc2_smul
  LocalStar.Quat.pc3_smul LocalStar.Quat.pc1_neg LocalStar.Quat.pc2_neg LocalStar.Quat.pc3_neg
  LocalStar.Quat.pc1_zero LocalStar.Quat.pc2_zero LocalStar.Quat.pc3_zero LocalStar.Quat.shift_a
  LocalStar.Quat.shift_b LocalStar.Quat.shift_c LocalStar.Quat.TT_q1 LocalStar.Quat.c_gT
  LocalStar.Quat.gT_pc LocalStar.Quat.gT_symm LocalStar.Quat.gT_self_nonneg
  LocalStar.Quat.sum3_sq_zero LocalStar.Quat.gT_self_eq_zero LocalStar.Quat.c_det
  LocalStar.Quat.det_pc_vol LocalStar.Quat.dot3_101 LocalStar.Quat.dot3_010 LocalStar.Quat.dot3_001
  LocalStar.Quat.uT_gram LocalStar.Quat.pc_gT LocalStar.Quat.c_gTcx LocalStar.Quat.gT_cx
  LocalStar.Quat.gT_fT_aa LocalStar.Quat.gT_fT_ab LocalStar.Quat.gT_fT_ac LocalStar.Quat.gT_fT_bb
  LocalStar.Quat.gT_fT_bc LocalStar.Quat.gT_fT_cc LocalStar.Quat.fT_gram_det
  LocalStar.Quat.vol_frame LocalStar.Quat.c_dotcrs LocalStar.Quat.gT_ofP LocalStar.Quat.gT_crossO
  LocalStar.Quat.h2_two LocalStar.Quat.flat_crossNaive LocalStar.Quat.crossNaive_unique
  LocalStar.Quat.c_half LocalStar.Quat.crossNaive_eq LocalStar.Quat.qmulNaive_eq
  LocalStar.Quat.ofH_toH LocalStar.Quat.toH_ofH LocalStar.Quat.toH_injective
  LocalStar.Quat.toH_qmul LocalStar.Quat.toH_qone LocalStar.Quat.toH_qadd LocalStar.Quat.toH_qconj
  LocalStar.Quat.toH_qneg LocalStar.Quat.qnorm_normH LocalStar.Quat.neg_sq_one
  LocalStar.Quat.hmulS_one_left LocalStar.Quat.hmulS_one_right LocalStar.Quat.hmulS_add_left
  LocalStar.Quat.hmulS_add_right LocalStar.Quat.hmulS_conj LocalStar.Quat.hmulS_conjL
  LocalStar.Quat.hmulS_anti LocalStar.Quat.hmulS_theta LocalStar.Quat.hmulS_negconj
  LocalStar.Quat.qmul_assoc LocalStar.Quat.qmul_one_left LocalStar.Quat.qmul_one_right
  LocalStar.Quat.qmul_add_left LocalStar.Quat.qmul_add_right LocalStar.Quat.toH_scalar
  LocalStar.Quat.qmul_qconj LocalStar.Quat.qconj_qmul_anti LocalStar.Quat.qnorm_qmul
  LocalStar.Quat.qnorm_nonneg LocalStar.Quat.sum2_zero LocalStar.Quat.qnorm_eq_zero
  LocalStar.Quat.qnorm_qzero LocalStar.Quat.qmul_no_zero_divisors LocalStar.Quat.toH_e1
  LocalStar.Quat.toH_e2 LocalStar.Quat.qmul_e1_e2 LocalStar.Quat.qmul_e2_e1
  LocalStar.Quat.eq_zero_of_eq_neg LocalStar.Quat.ne_neg_self LocalStar.Quat.ne_zero_of_sq_one
  LocalStar.Quat.qmul_noncomm LocalStar.Quat.qmul_orientations_differ LocalStar.Quat.qtheta_qmul
  LocalStar.Quat.h2_sq_ne_one LocalStar.Quat.qmulNaive_not_assoc LocalStar.Quat.qs_eq
  LocalStar.Quat.qs_orientation LocalStar.Quat.bqs_symm LocalStar.Quat.bqs_scalar
  LocalStar.Quat.gT_add_left LocalStar.Quat.gT_add_right LocalStar.Quat.qs_add
  LocalStar.Quat.gT_zero_right LocalStar.Quat.bqs_nondegenerate LocalStar.Quat.bqs_pure
  LocalStar.Quat.bqs_scalar_pure LocalStar.Quat.bqs_frame LocalStar.Quat.qs_frame
  LocalStar.Quat.qs_signature LocalStar.Quat.qs_ne_qnorm LocalStar.Quat.c_e11
  LocalStar.Quat.c_negone LocalStar.Quat.left_e1_sq LocalStar.Quat.left_e1_not_pure
  LocalStar.Quat.crossO_self LocalStar.Quat.u1_ne_zero LocalStar.Quat.negT_ne_zero
  LocalStar.Quat.cross_u1_not_complex LocalStar.Quat.zorn_vs_quaternion LocalStar.Quat.conjAct_neg
  LocalStar.Quat.qneg_ne LocalStar.Cliff.C4_ext LocalStar.Cliff.c_assoc0 LocalStar.Cliff.c_assoc1
  LocalStar.Cliff.c_assoc2 LocalStar.Cliff.c_assoc3 LocalStar.Cliff.c_assoc4
  LocalStar.Cliff.c_assoc5 LocalStar.Cliff.c_assoc6 LocalStar.Cliff.c_assoc7
  LocalStar.Cliff.c_assoc8 LocalStar.Cliff.c_assoc9 LocalStar.Cliff.c_assoc10
  LocalStar.Cliff.c_assoc11 LocalStar.Cliff.c_assoc12 LocalStar.Cliff.c_assoc13
  LocalStar.Cliff.c_assoc14 LocalStar.Cliff.c_assoc15 LocalStar.Cliff.isHom_base
  LocalStar.Cliff.isHom_next LocalStar.Cliff.checkL_sound LocalStar.Cliff.coords_evC
  LocalStar.Cliff.coords_inj LocalStar.Cliff.eqC_of_check LocalStar.Cliff.evC_sX
  LocalStar.Cliff.evC_sY LocalStar.Cliff.evC_sZ LocalStar.Cliff.isHom_cl4 LocalStar.Cliff.evC_mulD
  LocalStar.Cliff.evC_addD LocalStar.Cliff.evC_negD LocalStar.Cliff.evC_hatD
  LocalStar.Cliff.evC_scalD LocalStar.Cliff.evC_oneD LocalStar.Cliff.evC_vecG
  LocalStar.Cliff.evC_topG LocalStar.Cliff.assocC LocalStar.Cliff.ev_d1 LocalStar.Cliff.ev_d2
  LocalStar.Cliff.ev_d3 LocalStar.Cliff.ev_d4 LocalStar.Cliff.cmul_assoc LocalStar.Cliff.c_one_mul
  LocalStar.Cliff.c_mul_one LocalStar.Cliff.c_mul_add LocalStar.Cliff.c_add_mul
  LocalStar.Cliff.c_hat_mul LocalStar.Cliff.c_scal_comm LocalStar.Cliff.c_neg_mul
  LocalStar.Cliff.c_mul_neg LocalStar.Cliff.evS_x LocalStar.Cliff.evS_y LocalStar.Cliff.evS_z
  LocalStar.Cliff.evS_d1 LocalStar.Cliff.evS_d2 LocalStar.Cliff.evS_d3 LocalStar.Cliff.evS_d4
  LocalStar.Cliff.evS_s LocalStar.Cliff.one_cmul LocalStar.Cliff.cmul_one LocalStar.Cliff.cmul_add
  LocalStar.Cliff.add_cmul LocalStar.Cliff.hat_cmul LocalStar.Cliff.scal_cmul_comm
  LocalStar.Cliff.neg_cmul LocalStar.Cliff.cmul_neg LocalStar.Cliff.c_vec_sq
  LocalStar.Cliff.c_vec_polar LocalStar.Cliff.c_top_mul LocalStar.Cliff.c_top_sq
  LocalStar.Cliff.c_top_eq LocalStar.Cliff.evV_y1 LocalStar.Cliff.evV_y2 LocalStar.Cliff.evV_y3
  LocalStar.Cliff.evV_y4 LocalStar.Cliff.evV_y1p LocalStar.Cliff.evV_y2p LocalStar.Cliff.evV_y3p
  LocalStar.Cliff.evV_y4p LocalStar.Cliff.evV_d1 LocalStar.Cliff.evV_d2 LocalStar.Cliff.evV_d3
  LocalStar.Cliff.evV_d4 LocalStar.Cliff.evV_c LocalStar.Cliff.eval_qd LocalStar.Cliff.eval_two_mul
  LocalStar.Cliff.evC_top1 LocalStar.Cliff.evC_gen1 LocalStar.Cliff.evC_gen2
  LocalStar.Cliff.evC_gen3 LocalStar.Cliff.evC_gen4 LocalStar.Cliff.vec_sq
  LocalStar.Cliff.vec_polar LocalStar.Cliff.top_eq LocalStar.Cliff.top_cmul LocalStar.Cliff.top_sq
  LocalStar.Cliff.c_u1 LocalStar.Cliff.c_p1 LocalStar.Cliff.c_p2 LocalStar.Cliff.c_p3
  LocalStar.Cliff.c_p4 LocalStar.Cliff.c_p5 LocalStar.Cliff.c_p6 LocalStar.Cliff.c_p7
  LocalStar.Cliff.c_p8 LocalStar.Cliff.c_p9 LocalStar.Cliff.c_inv
  LocalStar.Cliff.c_conj_left LocalStar.Cliff.c_conj_right
  LocalStar.Cliff.c_shell_qd LocalStar.Cliff.shell_qd LocalStar.Cliff.phi_sq
  LocalStar.Cliff.phi_polar LocalStar.Cliff.c_omega_scalar LocalStar.Cliff.omega_scalar
  LocalStar.Cliff.omega_sq LocalStar.Cliff.omega_cmul LocalStar.Cliff.omega_comm_even
  LocalStar.Cliff.c_hat_vec LocalStar.Cliff.hat_vecG LocalStar.Cliff.omega_anticommG
  LocalStar.Cliff.omega_anticomm LocalStar.Cliff.c_not_central LocalStar.Cliff.ev_dG1
  LocalStar.Cliff.ev_dG3 LocalStar.Cliff.ev_dG4 LocalStar.Cliff.ev_eB1 LocalStar.Cliff.ev_eB2
  LocalStar.Cliff.ev_eB3 LocalStar.Cliff.ev_eB4 LocalStar.Cliff.ev_omega LocalStar.Cliff.evT_mul
  LocalStar.Cliff.two_mul_ne_zero' LocalStar.Cliff.neg_coord11 LocalStar.Cliff.omega_not_central
  LocalStar.Cliff.c_wedge LocalStar.Cliff.wedge_top LocalStar.Cliff.c_zomega LocalStar.Cliff.evZ
  LocalStar.Cliff.zomega_mul LocalStar.Cliff.zomega_comm LocalStar.Cliff.upow_succ
  LocalStar.Cliff.evW LocalStar.Cliff.withR_zero LocalStar.Cliff.fz LocalStar.Cliff.ev_u1
  LocalStar.Cliff.ev_u2 LocalStar.Cliff.ev_u3 LocalStar.Cliff.ev_u4 LocalStar.Cliff.ev_u5
  LocalStar.Cliff.ev_u6 LocalStar.Cliff.ev_u7 LocalStar.Cliff.ev_u8 LocalStar.Cliff.ev_u9
  LocalStar.Cliff.ev_u10 LocalStar.Cliff.step1 LocalStar.Cliff.step2 LocalStar.Cliff.step3
  LocalStar.Cliff.step4 LocalStar.Cliff.step5 LocalStar.Cliff.step6 LocalStar.Cliff.step7
  LocalStar.Cliff.step8 LocalStar.Cliff.step9 LocalStar.Cliff.upow_1 LocalStar.Cliff.upow_2
  LocalStar.Cliff.upow_3 LocalStar.Cliff.upow_4 LocalStar.Cliff.upow_5 LocalStar.Cliff.upow_6
  LocalStar.Cliff.upow_7 LocalStar.Cliff.upow_8 LocalStar.Cliff.upow_9 LocalStar.Cliff.upow_10
  LocalStar.Cliff.upow_five LocalStar.Cliff.upow_ten LocalStar.Cliff.negtwo_ne_zero
  LocalStar.Cliff.one_ne_negone LocalStar.Cliff.upow_ne_one LocalStar.Cliff.ev_tt
  LocalStar.Cliff.evT_scal LocalStar.Cliff.ev_r2 LocalStar.Cliff.ev_r3 LocalStar.Cliff.ev_r4
  LocalStar.Cliff.uS_lift LocalStar.Cliff.u_inv LocalStar.Cliff.ev_phiP LocalStar.Cliff.ev_phiCox
  LocalStar.Cliff.conj_phiG LocalStar.Cliff.c_sum_neg LocalStar.Cliff.coxF_q1
  LocalStar.Cliff.coxF_q2 LocalStar.Cliff.coxF_q3 LocalStar.Cliff.coxF_q4 LocalStar.Cliff.conj_phi
  LocalStar.Cliff.c_cox_none LocalStar.Cliff.shellZ_coxF LocalStar.Cliff.c_neg_neg
  LocalStar.Cliff.c_neg_scal LocalStar.Cliff.neg_negC LocalStar.Cliff.neg_scalC
  LocalStar.Cliff.conj_neg LocalStar.Cliff.nupow_1 LocalStar.Cliff.nupow_2 LocalStar.Cliff.nupow_3
  LocalStar.Cliff.nupow_4 LocalStar.Cliff.nupow_five LocalStar.Cliff.negu_ne_u
  LocalStar.FiveSq.tn_parity LocalStar.FiveSq.ofN_double LocalStar.FiveSq.ofN_double_succ
  LocalStar.FiveSq.tn_ofN_parity LocalStar.FiveSq.c_negodd LocalStar.FiveSq.z_parity
  LocalStar.FiveSq.tn_double_ne_one LocalStar.FiveSq.c_dd1 LocalStar.FiveSq.id_dd1
  LocalStar.FiveSq.z_double_ne_one LocalStar.FiveSq.c_eo LocalStar.FiveSq.c_eo2
  LocalStar.FiveSq.id_eo LocalStar.FiveSq.id_eo2 LocalStar.FiveSq.z_even_ne_odd
  LocalStar.FiveSq.c_os1 LocalStar.FiveSq.c_os2 LocalStar.FiveSq.odd_sq LocalStar.FiveSq.c_d1
  LocalStar.FiveSq.c_d2 LocalStar.FiveSq.c_d3 LocalStar.FiveSq.c_d4 LocalStar.FiveSq.c_d5
  LocalStar.FiveSq.c_d6 LocalStar.FiveSq.c_d7 LocalStar.FiveSq.c_d8 LocalStar.FiveSq.id_d1
  LocalStar.FiveSq.id_d2 LocalStar.FiveSq.id_d3 LocalStar.FiveSq.id_d4 LocalStar.FiveSq.id_d5
  LocalStar.FiveSq.id_d6 LocalStar.FiveSq.id_d7 LocalStar.FiveSq.id_d8
  LocalStar.FiveSq.fourZ_ne_zero LocalStar.FiveSq.sq5_halve LocalStar.FiveSq.absN_double
  LocalStar.FiveSq.sq5_zero_bound LocalStar.FiveSq.sq5_zero LocalStar.FiveSq.ofZ_fiveZ
  LocalStar.FiveSq.c_q1 LocalStar.FiveSq.id_q1 LocalStar.FiveSq.five_not_square
  LocalStar.FiveSq.sq5Q_zero LocalStar.FiveSq.norm5_eq_zero LocalStar.Cliff.zom_mul
  LocalStar.Cliff.zomega_one_mul LocalStar.Cliff.zomega_mul_one LocalStar.Cliff.norm5_ne_zero
  LocalStar.Cliff.c_inv1 LocalStar.Cliff.c_inv2 LocalStar.Cliff.id_inv1 LocalStar.Cliff.id_inv2
  LocalStar.Cliff.zomega_inv LocalStar.Cliff.zomega_inv' LocalStar.Cliff.zom_assoc
  LocalStar.Cliff.zomega_no_zero_divisors LocalStar.Cliff.c_zexp LocalStar.Cliff.zom_eq
  LocalStar.Cliff.fiveQ_ne_zero LocalStar.Cliff.neg_eight_ne_zero LocalStar.Cliff.zom_injective
  LocalStar.Cliff.zomega_inv_of_ne LocalStar.Cliff.zom_one_ne_zero
  LocalStar.Cliff.Task34GTests.test_four_square LocalStar.Cliff.Task34GTests.test_five_vs_one
  LocalStar.Cliff.Task34GTests.test_omega_sq LocalStar.Cliff.Task34GTests.test_omega_inv
  LocalStar.Cliff.Task34GTests.test_two_roots LocalStar.Selection.selection_choices_distinct
  LocalStar.SComplex.TrackedApproxData LocalStar.SComplex.TrackedApproxData.point
  LocalStar.SComplex.TrackedApproxEqv LocalStar.SComplex.TrackedApproxQ
  LocalStar.SComplex.TrackedApproxQ.mk LocalStar.SComplex.TrackedApproxQ.toPoint
  LocalStar.SComplex.TrackedApproxData.ofRep LocalStar.SComplex.TrackedApproxQ.ofPoint
  LocalStar.SComplex.trackedApproxQDist LocalStar.SComplex.TrackedFlowQ.toPoint
  LocalStar.SComplex.TrackedSummableFlow.toApproxData LocalStar.SComplex.TrackedFlowQ.toApproxQ
  LocalStar.SComplex.TrackedFlowData LocalStar.SComplex.TrackedSummableFlow.ofRat
  LocalStar.SComplex.Task34ATests.constData LocalStar.SComplex.Task34ATests.geoTracked
  LocalStar.Shell.shellAddr LocalStar.Shell.shellUV LocalStar.Shell.osum LocalStar.Shell.odot
  LocalStar.Shell.shellZ LocalStar.Shell.gramQuad LocalStar.Shell.uDir LocalStar.Shell.starAddr
  LocalStar.Shell.L5 LocalStar.Shell.cyc5 LocalStar.Shell.cyc5rev LocalStar.Shell.cyc5alt
  LocalStar.Shell.IsRootedTreeMap LocalStar.Shell.oind LocalStar.Shell.rootV
  LocalStar.Shell.reflectG LocalStar.Shell.swapO LocalStar.Shell.cox LocalStar.Shell.det4
  LocalStar.Shell.detC4 LocalStar.Shell.shellPt LocalStar.Shell.sqPol LocalStar.Shell.starPt
  LocalStar.Quat.H4 LocalStar.Quat.hmulS LocalStar.Quat.normH LocalStar.Quat.conjH
  LocalStar.Quat.addH LocalStar.Quat.negH LocalStar.Quat.smulH LocalStar.Quat.defH
  LocalStar.Quat.lagrH LocalStar.Quat.symH LocalStar.Quat.sQ LocalStar.Quat.sR LocalStar.Quat.sT
  LocalStar.Quat.sS LocalStar.Quat.checkH LocalStar.Quat.oneHP LocalStar.Quat.e1P
  LocalStar.Quat.e2P LocalStar.Quat.evH LocalStar.Quat.toLH LocalStar.Quat.val3 LocalStar.Quat.gT
  LocalStar.Quat.h2 LocalStar.Quat.pc1 LocalStar.Quat.pc2 LocalStar.Quat.pc3 LocalStar.Quat.ofP
  LocalStar.Quat.u1 LocalStar.Quat.u2 LocalStar.Quat.u3 LocalStar.Quat.crossO
  LocalStar.Quat.crossNaive LocalStar.Quat.qmul LocalStar.Quat.qmulNaive LocalStar.Quat.qone
  LocalStar.Quat.qzero LocalStar.Quat.qadd LocalStar.Quat.qneg LocalStar.Quat.qconj
  LocalStar.Quat.qnorm LocalStar.Quat.toH LocalStar.Quat.ofH LocalStar.Quat.e1 LocalStar.Quat.e2
  LocalStar.Quat.qs LocalStar.Quat.bqs LocalStar.Quat.fr0 LocalStar.Quat.fr1 LocalStar.Quat.fr2
  LocalStar.Quat.fr3 LocalStar.Quat.conjAct LocalStar.Cliff.P2 LocalStar.Cliff.Lv
  LocalStar.Cliff.base LocalStar.Cliff.next LocalStar.Cliff.C4 LocalStar.Cliff.cl4
  LocalStar.Cliff.vecG LocalStar.Cliff.topG LocalStar.Cliff.coords LocalStar.Cliff.vsN
  LocalStar.Cliff.n1 LocalStar.Cliff.n2 LocalStar.Cliff.n3 LocalStar.Cliff.n4 LocalStar.Cliff.n5
  LocalStar.Cliff.n6 LocalStar.Cliff.n7 LocalStar.Cliff.n8 LocalStar.Cliff.n9 LocalStar.Cliff.n10
  LocalStar.Cliff.n11 LocalStar.Cliff.n12 LocalStar.Cliff.n13 LocalStar.Cliff.n14
  LocalStar.Cliff.n15 LocalStar.Cliff.n16 LocalStar.Cliff.symC LocalStar.Cliff.k16
  LocalStar.Cliff.k32 LocalStar.Cliff.k48 LocalStar.Cliff.sX LocalStar.Cliff.sY LocalStar.Cliff.sZ
  LocalStar.Cliff.sD1 LocalStar.Cliff.sD2 LocalStar.Cliff.sD3 LocalStar.Cliff.sD4
  LocalStar.Cliff.LP LocalStar.Cliff.lhsA LocalStar.Cliff.rhsA LocalStar.Cliff.checkL
  LocalStar.Cliff.checkC LocalStar.Cliff.IsHom LocalStar.Cliff.pmap LocalStar.Cliff.evC
  LocalStar.Cliff.clK LocalStar.Cliff.valC3 LocalStar.Cliff.LPd LocalStar.Cliff.sS
  LocalStar.Cliff.LPs LocalStar.Cliff.valS LocalStar.Cliff.vY LocalStar.Cliff.vY'
  LocalStar.Cliff.LPv LocalStar.Cliff.qd LocalStar.Cliff.gen1 LocalStar.Cliff.gen2
  LocalStar.Cliff.gen3 LocalStar.Cliff.gen4 LocalStar.Cliff.valV LocalStar.Cliff.tv
  LocalStar.Cliff.fiveG LocalStar.Cliff.dG1 LocalStar.Cliff.dG3 LocalStar.Cliff.dG4
  LocalStar.Cliff.LT LocalStar.Cliff.phiG LocalStar.Cliff.phiP LocalStar.Cliff.withR
  LocalStar.Cliff.uPow1 LocalStar.Cliff.uPow2 LocalStar.Cliff.uPow3 LocalStar.Cliff.uPow4
  LocalStar.Cliff.uPow5 LocalStar.Cliff.uPow6 LocalStar.Cliff.uPow7 LocalStar.Cliff.uPow8
  LocalStar.Cliff.uPow9 LocalStar.Cliff.uPow10 LocalStar.Cliff.R_u1 LocalStar.Cliff.R_p1
  LocalStar.Cliff.R_p2 LocalStar.Cliff.R_p3 LocalStar.Cliff.R_p4 LocalStar.Cliff.R_p5
  LocalStar.Cliff.R_p6 LocalStar.Cliff.R_p7 LocalStar.Cliff.R_p8 LocalStar.Cliff.R_p9
  LocalStar.Cliff.R_inv LocalStar.Cliff.coxA LocalStar.Cliff.R_conj
  LocalStar.Cliff.conjMid LocalStar.Cliff.R_conj_left LocalStar.Cliff.R_conj_right
  LocalStar.Cliff.LS
  LocalStar.Cliff.phi LocalStar.Cliff.pa1 LocalStar.Cliff.pa2 LocalStar.Cliff.pa3
  LocalStar.Cliff.pa4 LocalStar.Cliff.pb1 LocalStar.Cliff.pb2 LocalStar.Cliff.pb3
  LocalStar.Cliff.pb4 LocalStar.Cliff.eight LocalStar.Cliff.omegaS LocalStar.Cliff.pw
  LocalStar.Cliff.eB1 LocalStar.Cliff.eB2 LocalStar.Cliff.eB3 LocalStar.Cliff.eB4
  LocalStar.Cliff.uS LocalStar.Cliff.upow LocalStar.Cliff.coxF LocalStar.Cliff.nupow
  LocalStar.FiveSq.X0 LocalStar.FiveSq.X1 LocalStar.FiveSq.X2 LocalStar.FiveSq.fiveS
  LocalStar.FiveSq.fourS LocalStar.FiveSq.fiveZ LocalStar.FiveSq.fiveQ LocalStar.FiveSq.e8p1
  LocalStar.Cliff.zom LocalStar.Cliff.norm5 LocalStar.Cliff.zexp

-- Task 35: Lie algebras of the quaternion, Clifford, response and Zorn structures -- every Task 35 declaration (generated by tools/gen_task35_lists.py)
#local_star_require
  LocalStar.Zorn.m3_ext LocalStar.Zorn.eqM_of_check LocalStar.Zorn.c_comm_addL
  LocalStar.Zorn.c_comm_addR LocalStar.Zorn.c_comm_smulL LocalStar.Zorn.c_comm_smulR
  LocalStar.Zorn.c_comm_anti LocalStar.Zorn.c_comm_self LocalStar.Zorn.c_jacobiM
  LocalStar.Zorn.c_tr_comm LocalStar.Zorn.c_tr_add LocalStar.Zorn.c_tr_neg LocalStar.Zorn.c_tr_smul
  LocalStar.Zorn.LinT_ext LocalStar.Zorn.mat_addL LocalStar.Zorn.mat_negL LocalStar.Zorn.mat_smulL
  LocalStar.Zorn.mat_zeroL LocalStar.Zorn.cx_comp LocalStar.Zorn.mat_compL LocalStar.Zorn.mat_commL
  LocalStar.Zorn.LinT_ext_mat LocalStar.Zorn.commL_add_left LocalStar.Zorn.commL_add_right
  LocalStar.Zorn.commL_smul_left LocalStar.Zorn.commL_smul_right LocalStar.Zorn.commL_self
  LocalStar.Zorn.commL_antisymm LocalStar.Zorn.commL_jacobi LocalStar.Zorn.trT_commL
  LocalStar.Zorn.trT_addL LocalStar.Zorn.trT_negL LocalStar.Zorn.trT_smulL LocalStar.Zorn.trT_zeroL
  LocalStar.Zorn.traceZero_zero LocalStar.Zorn.traceZero_add LocalStar.Zorn.traceZero_neg
  LocalStar.Zorn.traceZero_smul LocalStar.Zorn.traceZero_comm LocalStar.Zorn.trT_idL
  LocalStar.Zorn.c_derivZ_comm LocalStar.Zorn.c_derivZ_add LocalStar.Zorn.c_derivZ_smul
  LocalStar.Zorn.derivZ_coords_comm LocalStar.Zorn.derivZ_commL LocalStar.Zorn.derivZ_addL
  LocalStar.Zorn.derivZ_smulL LocalStar.Zorn.derivZ_injective LocalStar.Zorn.derivZ_comm_derivation
  LocalStar.Zorn.derivZ_lie_hom LocalStar.Zorn.mat_idL LocalStar.Zorn.mat_outerL
  LocalStar.Zorn.mat_sOf LocalStar.Zorn.c_tr_sMat LocalStar.Zorn.trT_sOf LocalStar.Zorn.c_DN
  LocalStar.Zorn.c_DB LocalStar.Zorn.c_NB LocalStar.Zorn.c_NN LocalStar.Zorn.c_BB
  LocalStar.Zorn.DN_coord LocalStar.Zorn.DB_coord LocalStar.Zorn.comm_derivZ_derivNu
  LocalStar.Zorn.cl_negprec LocalStar.Zorn.comm_derivZ_derivBe LocalStar.Zorn.comm_derivNu_derivBe
  LocalStar.Zorn.comm_derivNu_derivNu LocalStar.Zorn.comm_derivBe_derivBe
  LocalStar.Zorn.derivFam_derivation LocalStar.Zorn.toZ8_derivFam LocalStar.Zorn.c_readA
  LocalStar.Zorn.c_readX1 LocalStar.Zorn.c_readX2 LocalStar.Zorn.c_readX3 LocalStar.Zorn.read_A
  LocalStar.Zorn.read_X1 LocalStar.Zorn.read_X2 LocalStar.Zorn.read_X3 LocalStar.Zorn.neg_inj'
  LocalStar.Zorn.derivFam_injective LocalStar.Quat.c_hbr_formula LocalStar.Quat.c_pbr_jacobi
  LocalStar.Quat.c_jac_assoc LocalStar.Quat.c_sum6_zero LocalStar.Quat.c_hbr_addL
  LocalStar.Quat.c_hbr_addR LocalStar.Quat.c_hbr_smulL LocalStar.Quat.c_hbr_smulR
  LocalStar.Quat.c_hbr_self LocalStar.Quat.c_hbr_anti LocalStar.Quat.c_hbr_scal
  LocalStar.Quat.c_hbr_conj LocalStar.Quat.hbr_formula LocalStar.Quat.assocH_zero
  LocalStar.Quat.toH_qsmul LocalStar.Quat.toH_qzero LocalStar.Quat.toH_qbr
  LocalStar.Quat.qbr_add_left LocalStar.Quat.qbr_add_right LocalStar.Quat.qbr_smul_left
  LocalStar.Quat.qbr_smul_right LocalStar.Quat.qbr_self LocalStar.Quat.qbr_antisymm
  LocalStar.Quat.toH_qjac LocalStar.Quat.qbr_jacobi_of_assoc LocalStar.Quat.qbr_jacobi
  LocalStar.Quat.qbr_eq LocalStar.Quat.isPure_qbr LocalStar.Quat.qbr_pure
  LocalStar.Quat.qbr_scalar_left LocalStar.Quat.qbr_scalar_right LocalStar.Quat.qconj_qbr
  LocalStar.Quat.pc1_crossO LocalStar.Quat.pc2_crossO LocalStar.Quat.pc3_crossO
  LocalStar.Quat.c_cr_addR1 LocalStar.Quat.c_cr_addR2 LocalStar.Quat.c_cr_addR3
  LocalStar.Quat.c_cr_addL1 LocalStar.Quat.c_cr_addL2 LocalStar.Quat.c_cr_addL3
  LocalStar.Quat.c_cr_smulR1 LocalStar.Quat.c_cr_smulR2 LocalStar.Quat.c_cr_smulR3
  LocalStar.Quat.c_cr_smulL1 LocalStar.Quat.c_cr_smulL2 LocalStar.Quat.c_cr_smulL3
  LocalStar.Quat.crossO_add_right LocalStar.Quat.crossO_add_left LocalStar.Quat.crossO_smul_right
  LocalStar.Quat.crossO_smul_left LocalStar.Quat.c_u12 LocalStar.Quat.c_u23 LocalStar.Quat.c_u31
  LocalStar.Quat.pc1_u1 LocalStar.Quat.pc2_u1 LocalStar.Quat.pc3_u1 LocalStar.Quat.pc1_u2
  LocalStar.Quat.pc2_u2 LocalStar.Quat.pc3_u2 LocalStar.Quat.pc1_u3 LocalStar.Quat.pc2_u3
  LocalStar.Quat.pc3_u3 LocalStar.Quat.crossO_u12 LocalStar.Quat.crossO_u23
  LocalStar.Quat.crossO_u31 LocalStar.Quat.qbr_frame LocalStar.Quat.qbr_frame_pos
  LocalStar.Quat.qbr_frame_neg LocalStar.Quat.qbr_e1_e2 LocalStar.Quat.qbr_e1_e2_ne
  LocalStar.Quat.c_cr_anti1 LocalStar.Quat.c_cr_anti2 LocalStar.Quat.c_cr_anti3
  LocalStar.Quat.crossO_anti LocalStar.Quat.c_cr_hom LocalStar.Quat.crossO_crossO
  LocalStar.Quat.addT_negT_cancel LocalStar.Quat.c_cr_jac LocalStar.Quat.crossO_jacobi
  LocalStar.Quat.c_skew LocalStar.Quat.adQ_skew LocalStar.Quat.adQ_add LocalStar.Quat.adQ_smul
  LocalStar.Quat.adQ_crossO LocalStar.Quat.c_inv1 LocalStar.Quat.c_inv2 LocalStar.Quat.c_inv3
  LocalStar.Quat.vecOf_adQ LocalStar.Quat.adQ_injective LocalStar.Quat.ofP_expand
  LocalStar.Quat.linT_frame LocalStar.Quat.skew_swap LocalStar.Quat.skew_diag
  LocalStar.Quat.c_surj1 LocalStar.Quat.c_surj2 LocalStar.Quat.c_surj3 LocalStar.Quat.adQ_vecOf
  LocalStar.Quat.adQ_bijective LocalStar.Quat.qbr_pure_ad LocalStar.Quat.h2_double
  LocalStar.Quat.smulT_h2_double LocalStar.Quat.adQ_half_bracket LocalStar.Quat.crossO_u12_ne
  LocalStar.Quat.adQ_unscaled_fails LocalStar.Quat.c_orient1 LocalStar.Quat.c_orient2
  LocalStar.Quat.c_orient3 LocalStar.Quat.negT_crossO LocalStar.Quat.negT_negT
  LocalStar.Quat.orient_iso LocalStar.Quat.crossO_orientations_differ LocalStar.Quat.one_sq
  LocalStar.Quat.skewT_commL LocalStar.Quat.skewT_traceZero LocalStar.Quat.c_gTadd
  LocalStar.Quat.gT_comb LocalStar.Quat.c_four LocalStar.Quat.sOf_not_skew
  LocalStar.Quat.traceZero_ne_skew LocalStar.Quat.ttT_mem_adQ LocalStar.Quat.histJ_ttT_mem_adQ
  LocalStar.Quat.adQ_derivation LocalStar.Quat.adQ_derivZ_hom LocalStar.Quat.c_bac1
  LocalStar.Quat.c_bac2 LocalStar.Quat.c_bac3 LocalStar.Quat.crossO_bac LocalStar.Quat.ttT_cwedge
  LocalStar.Quat.ttT_cwedge_adQ LocalStar.Quat.cact_opAdd LocalStar.Quat.ttT_opAdd
  LocalStar.Quat.liftC_skew LocalStar.Quat.c_lift1 LocalStar.Quat.c_lift2 LocalStar.Quat.c_lift3
  LocalStar.Quat.lift_sum LocalStar.Quat.ttT_liftC LocalStar.Quat.ttT_surjective_skew
  LocalStar.Quat.ttT_image_eq_skew LocalStar.Cliff.c_biv_comm LocalStar.Cliff.c_biv_vec
  LocalStar.Cliff.c_g12 LocalStar.Cliff.c_g13 LocalStar.Cliff.c_g23 LocalStar.Cliff.c_g14
  LocalStar.Cliff.c_g24 LocalStar.Cliff.c_g34 LocalStar.Cliff.c_bbr_anti LocalStar.Cliff.c_bbr_self
  LocalStar.Cliff.c_bbr_addL LocalStar.Cliff.c_bbr_smulL LocalStar.Cliff.c_bbr_addR
  LocalStar.Cliff.c_bbr_smulR LocalStar.Cliff.c_bbr_jacobi LocalStar.Cliff.c_act_hom
  LocalStar.Cliff.c_act_skew LocalStar.Cliff.biv_ext LocalStar.Cliff.v4_ext
  LocalStar.Cliff.eqB_of_check LocalStar.Cliff.eqV_of_check LocalStar.Cliff.evC_bivC
  LocalStar.Cliff.evC_vecV LocalStar.Cliff.evB_bbr LocalStar.Cliff.evV_act LocalStar.Cliff.evB_sB
  LocalStar.Cliff.evB_sC6 LocalStar.Cliff.evV_sYv LocalStar.Cliff.ev_pd1 LocalStar.Cliff.ev_pd2
  LocalStar.Cliff.ev_pd3 LocalStar.Cliff.ev_pd4 LocalStar.Cliff.biv_comm
  LocalStar.Cliff.biv_vec_comm LocalStar.Cliff.gen_mul_gen_12 LocalStar.Cliff.gen_mul_gen_13
  LocalStar.Cliff.gen_mul_gen_23 LocalStar.Cliff.gen_mul_gen_14 LocalStar.Cliff.gen_mul_gen_24
  LocalStar.Cliff.gen_mul_gen_34 LocalStar.Cliff.bivC_injective LocalStar.Cliff.bbr_antisymm
  LocalStar.Cliff.bbr_self LocalStar.Cliff.bbr_add_left LocalStar.Cliff.bbr_smul_left
  LocalStar.Cliff.bbr_add_right LocalStar.Cliff.bbr_smul_right LocalStar.Cliff.bbr_jacobi
  LocalStar.Cliff.actG_bbr LocalStar.Cliff.actG_skew LocalStar.Cliff.c_act_add
  LocalStar.Cliff.c_act_smul LocalStar.Cliff.LinV_ext LocalStar.Cliff.actL_skew
  LocalStar.Cliff.c_fexp1 LocalStar.Cliff.c_fexp2 LocalStar.Cliff.c_fexp3 LocalStar.Cliff.c_fexp4
  LocalStar.Cliff.frame_expand LocalStar.Cliff.linV_frame LocalStar.Cliff.c_qr1
  LocalStar.Cliff.c_qr2 LocalStar.Cliff.c_qr3 LocalStar.Cliff.c_qr4 LocalStar.Cliff.c_ql1
  LocalStar.Cliff.c_ql2 LocalStar.Cliff.c_ql3 LocalStar.Cliff.c_ql4 LocalStar.Cliff.qdV_fe1_right
  LocalStar.Cliff.qdV_fe2_right LocalStar.Cliff.qdV_fe3_right LocalStar.Cliff.qdV_fe4_right
  LocalStar.Cliff.qdV_fe1_left LocalStar.Cliff.qdV_fe2_left LocalStar.Cliff.qdV_fe3_left
  LocalStar.Cliff.qdV_fe4_left LocalStar.Cliff.solve_lin LocalStar.Cliff.diag_zero
  LocalStar.Cliff.c_surjB1 LocalStar.Cliff.c_surjB2 LocalStar.Cliff.c_surjB3
  LocalStar.Cliff.c_surjB4 LocalStar.Cliff.actG_bivOf LocalStar.Cliff.c_read12
  LocalStar.Cliff.c_read13 LocalStar.Cliff.c_read23 LocalStar.Cliff.c_read14
  LocalStar.Cliff.c_read24 LocalStar.Cliff.c_read34 LocalStar.Cliff.cancel_inv
  LocalStar.Cliff.bivOf_actL LocalStar.Cliff.actL_injective LocalStar.Cliff.actL_bijective
  LocalStar.Cliff.pos_add' LocalStar.Cliff.ne_of_pos' LocalStar.Cliff.two_pos'
  LocalStar.Cliff.h2_pos LocalStar.Cliff.fiveG_pos LocalStar.Cliff.dS1_ne LocalStar.Cliff.dS3_ne
  LocalStar.Cliff.dS4_ne LocalStar.Cliff.phi_eq LocalStar.Cliff.frameInv_q1
  LocalStar.Cliff.frameInv_q2 LocalStar.Cliff.frameInv_q3 LocalStar.Cliff.frameInv_q4
  LocalStar.Cliff.c_ff1 LocalStar.Cliff.c_ff2 LocalStar.Cliff.c_ff3 LocalStar.Cliff.c_ff4
  LocalStar.Cliff.frameOf_frameInv LocalStar.Cliff.c_fi1 LocalStar.Cliff.c_fi2
  LocalStar.Cliff.c_fi3 LocalStar.Cliff.c_fi4 LocalStar.Cliff.half_coeff
  LocalStar.Cliff.frameInv_frameOf LocalStar.Cliff.vecV_injective LocalStar.Cliff.phi_injective
  LocalStar.Cliff.c_half_vec LocalStar.Cliff.half_vec LocalStar.Cliff.phi_actS
  LocalStar.Cliff.actS_unique LocalStar.Cliff.actS_skew LocalStar.Cliff.frameOf_injective
  LocalStar.Cliff.c_fsub1 LocalStar.Cliff.c_fsub2 LocalStar.Cliff.c_fsub3 LocalStar.Cliff.c_fsub4
  LocalStar.Cliff.frameOf_subS LocalStar.Cliff.c_fadd1 LocalStar.Cliff.c_fadd2
  LocalStar.Cliff.c_fadd3 LocalStar.Cliff.c_fadd4 LocalStar.Cliff.frameOf_addS
  LocalStar.Cliff.c_fsm1 LocalStar.Cliff.c_fsm2 LocalStar.Cliff.c_fsm3 LocalStar.Cliff.c_fsm4
  LocalStar.Cliff.frameOf_smulS LocalStar.Cliff.frameInv_addV4 LocalStar.Cliff.frameInv_smulV4
  LocalStar.Cliff.actS_bbr LocalStar.Cliff.frameOf_actS LocalStar.Cliff.actS_injective
  LocalStar.Cliff.qdV_frameOf LocalStar.Cliff.toFrame_skew LocalStar.Cliff.actS_surjective
  LocalStar.Cliff.c_fwd_mul LocalStar.Cliff.evH_hmul LocalStar.Cliff.fwdG_hom
  LocalStar.Cliff.evC_fwdH LocalStar.Cliff.c_al LocalStar.Cliff.c_be LocalStar.Cliff.shell_alpha
  LocalStar.Cliff.shell_beta LocalStar.Cliff.shell_gamma LocalStar.Cliff.fwdS_mul
  LocalStar.Cliff.evenPart_evenOf LocalStar.Cliff.c_hat_add LocalStar.Cliff.c_hat_neg
  LocalStar.Cliff.c_hat_scal LocalStar.Cliff.c_hat_split LocalStar.Cliff.c_hat_even
  LocalStar.Cliff.hat_add LocalStar.Cliff.hat_neg LocalStar.Cliff.hat_scal
  LocalStar.Cliff.hat_split LocalStar.Cliff.hat_evenOf LocalStar.Cliff.isEven_zero
  LocalStar.Cliff.isEven_scal LocalStar.Cliff.isEven_one LocalStar.Cliff.isEven_add
  LocalStar.Cliff.isEven_neg LocalStar.Cliff.isEven_mul LocalStar.Cliff.isEven_smul
  LocalStar.Cliff.isEven_evenOf LocalStar.Cliff.two_ne' LocalStar.Cliff.dbl_zero
  LocalStar.Cliff.even_eq_evenOf LocalStar.Cliff.evenOf_injective LocalStar.Cliff.isEven_iff
  LocalStar.Cliff.evBasis1_eq LocalStar.Cliff.evBasisTop_eq LocalStar.Cliff.evBasis_g12
  LocalStar.Cliff.evBasis_g13 LocalStar.Cliff.evBasis_g23 LocalStar.Cliff.evBasis_g14
  LocalStar.Cliff.evBasis_g24 LocalStar.Cliff.evBasis_g34 LocalStar.Cliff.c_fwd_coord
  LocalStar.Cliff.c_k13 LocalStar.Cliff.c_k23 LocalStar.Cliff.c_k14a LocalStar.Cliff.c_k24a
  LocalStar.Cliff.c_k14b LocalStar.Cliff.c_k34 LocalStar.Cliff.k13 LocalStar.Cliff.k23
  LocalStar.Cliff.k14a LocalStar.Cliff.k24a LocalStar.Cliff.k14b LocalStar.Cliff.k34
  LocalStar.Cliff.fwdCoord_shell LocalStar.Cliff.fwdS_coords LocalStar.Cliff.ev_ext
  LocalStar.Cliff.kp_ext LocalStar.Cliff.hq_ext LocalStar.Cliff.c_i1 LocalStar.Cliff.c_i2
  LocalStar.Cliff.c_i3 LocalStar.Cliff.c_i4 LocalStar.Cliff.c_i5 LocalStar.Cliff.c_i6
  LocalStar.Cliff.c_i7 LocalStar.Cliff.fin1 LocalStar.Cliff.fin2 LocalStar.Cliff.fin3
  LocalStar.Cliff.evS_invS LocalStar.Cliff.c_j1 LocalStar.Cliff.c_j2 LocalStar.Cliff.c_j3
  LocalStar.Cliff.c_j4 LocalStar.Cliff.c_j5 LocalStar.Cliff.c_j6 LocalStar.Cliff.c_j7
  LocalStar.Cliff.invS_evS LocalStar.Cliff.fwdS_even LocalStar.Cliff.invH_fwdS
  LocalStar.Cliff.fwdS_invH LocalStar.Cliff.fwdS_injective LocalStar.Cliff.c_fwd_add
  LocalStar.Cliff.c_fwd_one LocalStar.Cliff.c_fwd_I LocalStar.Cliff.c_fwd_J LocalStar.Cliff.c_fwd_K
  LocalStar.Cliff.c_fwd_smul LocalStar.Cliff.c_II LocalStar.Cliff.c_JJ LocalStar.Cliff.c_IJ
  LocalStar.Cliff.c_WW LocalStar.Cliff.isHom_shell LocalStar.Cliff.evK_I LocalStar.Cliff.evK_J
  LocalStar.Cliff.evK_W LocalStar.Cliff.evK_a LocalStar.Cliff.evK_b LocalStar.Cliff.evK_al
  LocalStar.Cliff.evK_be LocalStar.Cliff.evK_ga LocalStar.Cliff.evK_fwd LocalStar.Cliff.kemb_eq
  LocalStar.Cliff.fwdS_add LocalStar.Cliff.fwdS_one LocalStar.Cliff.fwdS_I LocalStar.Cliff.fwdS_J
  LocalStar.Cliff.fwdS_K LocalStar.Cliff.fwdS_smul LocalStar.Cliff.IS_sq LocalStar.Cliff.JS_sq
  LocalStar.Cliff.IS_JS_anti LocalStar.Cliff.IS_even LocalStar.Cliff.JS_even
  LocalStar.Cliff.eqK_of_check LocalStar.Cliff.c_kmul_comm LocalStar.Cliff.c_kmul_assoc
  LocalStar.Cliff.c_kmul_add LocalStar.Cliff.c_kone_mul LocalStar.Cliff.c_kadd_comm
  LocalStar.Cliff.c_kadd_assoc LocalStar.Cliff.c_kzero_add LocalStar.Cliff.c_kadd_neg
  LocalStar.Cliff.kmulW_comm LocalStar.Cliff.kmulW_assoc LocalStar.Cliff.kmulW_add
  LocalStar.Cliff.koneW_mul LocalStar.Cliff.kaddW_comm LocalStar.Cliff.kaddW_assoc
  LocalStar.Cliff.kzeroW_add LocalStar.Cliff.kaddW_neg LocalStar.Cliff.koneW_ne_zero
  LocalStar.Cliff.kmulW_inv LocalStar.Cliff.c_zk_add LocalStar.Cliff.c_zk_one
  LocalStar.Cliff.evK_zk LocalStar.Cliff.kemb_mul LocalStar.Cliff.kemb_add LocalStar.Cliff.kemb_one
  LocalStar.Cliff.kemb_injective LocalStar.Cliff.kemb_even LocalStar.Cliff.evK_sEv
  LocalStar.Cliff.c_zk_central LocalStar.Cliff.kemb_central LocalStar.Cliff.c_comI
  LocalStar.Cliff.c_comJ LocalStar.Cliff.c_add_negself LocalStar.Cliff.ls_add_neg
  LocalStar.Cliff.posdbl_zero LocalStar.Cliff.negdbl_zero LocalStar.Cliff.pd1_ne
  LocalStar.Cliff.pd3_ne LocalStar.Cliff.comm_zero_I LocalStar.Cliff.comm_zero_J
  LocalStar.Cliff.c_top_back LocalStar.Cliff.even_center_of_comm LocalStar.Cliff.even_center
  LocalStar.Cliff.c_fwd_neg LocalStar.Cliff.fwdS_neg LocalStar.Cliff.invH_mul
  LocalStar.Cliff.invH_add LocalStar.Cliff.invH_smul LocalStar.Cliff.invH_one
  LocalStar.Cliff.even_clifford_hamilton LocalStar.Cliff.fwdS_expand LocalStar.Cliff.even_kw_basis
  LocalStar.Cliff.eqH_of_check LocalStar.Cliff.c_ham_std LocalStar.Cliff.hamW_eq
  LocalStar.Cliff.c_quatH LocalStar.Cliff.quatH_mul LocalStar.Cliff.quatH_injective
  LocalStar.Cliff.quatH_add LocalStar.Cliff.quatH_neg LocalStar.Cliff.quatH_bracket
  LocalStar.Cliff.fwdS_pure LocalStar.Cliff.biv_pure LocalStar.Cliff.pure_bracket
  LocalStar.Cliff.uS_evenOf LocalStar.Cliff.uInv_evenOf LocalStar.Cliff.uS_even
  LocalStar.Cliff.uInv_even LocalStar.Cliff.uInv_mul_uS LocalStar.Cliff.ls_one_mul
  LocalStar.Cliff.ls_mul_one LocalStar.Cliff.conjU_mul LocalStar.Cliff.conjU_one
  LocalStar.Cliff.conjU_add LocalStar.Cliff.conjU_neg LocalStar.Cliff.conjU_lsComm
  LocalStar.Cliff.conjU_even LocalStar.Cliff.conjU_kemb LocalStar.Cliff.c_sc_sym
  LocalStar.Cliff.sc_mul_comm LocalStar.Cliff.conjU_sc LocalStar.Cliff.c_sc_top
  LocalStar.Cliff.sc_omega_even LocalStar.Cliff.omega_coef_ne LocalStar.Cliff.mul_cancel_left'
  LocalStar.Cliff.omega_conj LocalStar.Cliff.conjU_tp LocalStar.Cliff.bivC_even
  LocalStar.Cliff.conjU_biv LocalStar.Cliff.c_biv_add LocalStar.Cliff.biv_add
  LocalStar.Cliff.dbl_cancel LocalStar.Cliff.addB_self_inj LocalStar.Cliff.lsComm_biv
  LocalStar.Cliff.conjB_bbr LocalStar.Cliff.Task35Tests.test_I_ne_J
  LocalStar.Cliff.Task35Tests.self_dbl_zero LocalStar.Cliff.Task35Tests.c_t23
  LocalStar.Cliff.Task35Tests.test_unscaled_bracket LocalStar.Cliff.Task35Tests.test_kinv_omega
  LocalStar.Cliff.Task35Tests.test_units LocalStar.Cliff.Task35Tests.test_spin_group
  LocalStar.opMul_smul_left LocalStar.opMul_smul_right LocalStar.c_sm2 LocalStar.sm2
  LocalStar.comm_smul_left LocalStar.comm_smul_right LocalStar.comm_eq_opSub LocalStar.comm_comm_eq
  LocalStar.c_jac6 LocalStar.comm_jacobi LocalStar.symm_skew_zero LocalStar.lieGen_comm
  LocalStar.linSpan_sub_lieGen LocalStar.firstComm_sub_lieGen LocalStar.linSpan_symm
  LocalStar.firstComm_skew LocalStar.respFam_symm LocalStar.resp_span_not_closed
  LocalStar.umul_assoc LocalStar.umul_sub_left LocalStar.umul_sub_right LocalStar.ucomm_comm_eq
  LocalStar.ucomm_jacobi LocalStar.comm_zero_arity LocalStar.resp_controls
  LocalStar.resp_controls_two LocalStar.resp_controls_four LocalStar.Zorn.maddG
  LocalStar.Zorn.mnegG LocalStar.Zorn.msmulG LocalStar.Zorn.mmulG LocalStar.Zorn.mcommG
  LocalStar.Zorn.checkM LocalStar.Zorn.evM LocalStar.Zorn.j9 LocalStar.Zorn.j18 LocalStar.Zorn.j27
  LocalStar.Zorn.sMa LocalStar.Zorn.sMb LocalStar.Zorn.sMc LocalStar.Zorn.sCm LocalStar.Zorn.valM
  LocalStar.Zorn.compL LocalStar.Zorn.addL LocalStar.Zorn.negL LocalStar.Zorn.smulL
  LocalStar.Zorn.zeroL LocalStar.Zorn.idL LocalStar.Zorn.commL LocalStar.Zorn.TraceZero
  LocalStar.Zorn.commD LocalStar.Zorn.mvA1 LocalStar.Zorn.mvA2 LocalStar.Zorn.mvA3
  LocalStar.Zorn.sMz1 LocalStar.Zorn.sMz2 LocalStar.Zorn.sMt LocalStar.Zorn.pn1 LocalStar.Zorn.pn2
  LocalStar.Zorn.pn3 LocalStar.Zorn.pb1 LocalStar.Zorn.pb2 LocalStar.Zorn.pb3 LocalStar.Zorn.cmG
  LocalStar.Zorn.valZM LocalStar.Zorn.outerL LocalStar.Zorn.sOf LocalStar.Zorn.idM
  LocalStar.Zorn.outerM LocalStar.Zorn.sMatG LocalStar.Zorn.valD3 LocalStar.Zorn.derivFam
  LocalStar.Zorn.famG LocalStar.Zorn.ptA LocalStar.Zorn.ptX1 LocalStar.Zorn.ptX2
  LocalStar.Zorn.ptX3 LocalStar.Zorn.valF LocalStar.Quat.hbr LocalStar.Quat.pbrH
  LocalStar.Quat.assocH LocalStar.Quat.sum6 LocalStar.Quat.jacH LocalStar.Quat.sC
  LocalStar.Quat.zeroHP LocalStar.Quat.scalHP LocalStar.Quat.valB LocalStar.Quat.qsmul
  LocalStar.Quat.qbr LocalStar.Quat.IsPure LocalStar.Quat.valQ LocalStar.Quat.qjac
  LocalStar.Quat.vX1 LocalStar.Quat.vX2 LocalStar.Quat.vX3 LocalStar.Quat.vY1 LocalStar.Quat.vY2
  LocalStar.Quat.vY3 LocalStar.Quat.vZ1 LocalStar.Quat.vZ2 LocalStar.Quat.vZ3 LocalStar.Quat.vW1
  LocalStar.Quat.vW2 LocalStar.Quat.vW3 LocalStar.Quat.vS LocalStar.Quat.vC LocalStar.Quat.crV
  LocalStar.Quat.valT LocalStar.Quat.e3P LocalStar.Quat.e1H LocalStar.Quat.e2H LocalStar.Quat.valS1
  LocalStar.Quat.tX LocalStar.Quat.tY LocalStar.Quat.tZ LocalStar.Quat.tup LocalStar.Quat.crT
  LocalStar.Quat.adQ LocalStar.Quat.vecOf LocalStar.Quat.valFr LocalStar.Quat.liftB1
  LocalStar.Quat.liftB2 LocalStar.Quat.liftB3 LocalStar.Quat.liftC LocalStar.Quat.sV
  LocalStar.Quat.pV1 LocalStar.Quat.pV2 LocalStar.Quat.pV3 LocalStar.Cliff.Biv LocalStar.Cliff.V4
  LocalStar.Cliff.bivC LocalStar.Cliff.vecV LocalStar.Cliff.bbrG LocalStar.Cliff.actG
  LocalStar.Cliff.addB LocalStar.Cliff.negB LocalStar.Cliff.smulB LocalStar.Cliff.addV4
  LocalStar.Cliff.negV4 LocalStar.Cliff.smulV4 LocalStar.Cliff.qdV LocalStar.Cliff.zeroB
  LocalStar.Cliff.ix18 LocalStar.Cliff.ix19 LocalStar.Cliff.ix20 LocalStar.Cliff.ix21
  LocalStar.Cliff.ix22 LocalStar.Cliff.ix23 LocalStar.Cliff.ix24 LocalStar.Cliff.ix25
  LocalStar.Cliff.ix26 LocalStar.Cliff.sB LocalStar.Cliff.sC6 LocalStar.Cliff.sE6
  LocalStar.Cliff.sYv LocalStar.Cliff.sZv LocalStar.Cliff.pd1 LocalStar.Cliff.pd2
  LocalStar.Cliff.pd3 LocalStar.Cliff.pd4 LocalStar.Cliff.pcs LocalStar.Cliff.LB
  LocalStar.Cliff.checkB LocalStar.Cliff.checkV LocalStar.Cliff.bToL LocalStar.Cliff.vToL
  LocalStar.Cliff.valBv LocalStar.Cliff.evB LocalStar.Cliff.evV LocalStar.Cliff.fe1
  LocalStar.Cliff.fe2 LocalStar.Cliff.fe3 LocalStar.Cliff.fe4 LocalStar.Cliff.LinV
  LocalStar.Cliff.SkewV LocalStar.Cliff.actL LocalStar.Cliff.bivOf LocalStar.Cliff.valQ4
  LocalStar.Cliff.vn12 LocalStar.Cliff.vn13 LocalStar.Cliff.vn14 LocalStar.Cliff.vn23
  LocalStar.Cliff.vn24 LocalStar.Cliff.vn34 LocalStar.Cliff.vw2 LocalStar.Cliff.vw3
  LocalStar.Cliff.vw4 LocalStar.Cliff.vy1 LocalStar.Cliff.vy2 LocalStar.Cliff.vy3
  LocalStar.Cliff.vy4 LocalStar.Cliff.vd1 LocalStar.Cliff.vd2 LocalStar.Cliff.vd3
  LocalStar.Cliff.vd4 LocalStar.Cliff.bInv LocalStar.Cliff.yInv LocalStar.Cliff.dS1
  LocalStar.Cliff.dS3 LocalStar.Cliff.dS4 LocalStar.Cliff.bbrS LocalStar.Cliff.actSF
  LocalStar.Cliff.frameOf LocalStar.Cliff.frameInv LocalStar.Cliff.vh LocalStar.Cliff.fI1
  LocalStar.Cliff.fI2 LocalStar.Cliff.fI3 LocalStar.Cliff.fI4 LocalStar.Cliff.valFI
  LocalStar.Cliff.pa LocalStar.Cliff.gS1 LocalStar.Cliff.gS2 LocalStar.Cliff.gS3
  LocalStar.Cliff.gS4 LocalStar.Cliff.valFA LocalStar.Cliff.actS LocalStar.Cliff.subS
  LocalStar.Cliff.addS LocalStar.Cliff.smulS LocalStar.Cliff.valFG LocalStar.Cliff.LinS
  LocalStar.Cliff.SkewS LocalStar.Cliff.toFrame LocalStar.Cliff.KP LocalStar.Cliff.HQ
  LocalStar.Cliff.kaddG LocalStar.Cliff.knegG LocalStar.Cliff.kmulG LocalStar.Cliff.ksmulG
  LocalStar.Cliff.hmulG LocalStar.Cliff.zKG LocalStar.Cliff.fwdG LocalStar.Cliff.ix27
  LocalStar.Cliff.sHa LocalStar.Cliff.sHb LocalStar.Cliff.hp LocalStar.Cliff.hq LocalStar.Cliff.hr
  LocalStar.Cliff.hd1 LocalStar.Cliff.hd2 LocalStar.Cliff.hd3 LocalStar.Cliff.hd4
  LocalStar.Cliff.LH LocalStar.Cliff.sI LocalStar.Cliff.sJ LocalStar.Cliff.sW LocalStar.Cliff.sAl
  LocalStar.Cliff.sBe LocalStar.Cliff.sGa LocalStar.Cliff.evK LocalStar.Cliff.evH
  LocalStar.Cliff.IS LocalStar.Cliff.JS LocalStar.Cliff.KW LocalStar.Cliff.HW LocalStar.Cliff.fwdS
  LocalStar.Cliff.hamW LocalStar.Cliff.valH LocalStar.Cliff.tq LocalStar.Cliff.tt2
  LocalStar.Cliff.Ev LocalStar.Cliff.evenOf LocalStar.Cliff.evenPart LocalStar.Cliff.dblEv
  LocalStar.Cliff.IsEven LocalStar.Cliff.evBasis1 LocalStar.Cliff.evBasisTop
  LocalStar.Cliff.fwdCoordG LocalStar.Cliff.h8c LocalStar.Cliff.valh LocalStar.Cliff.evS
  LocalStar.Cliff.h4 LocalStar.Cliff.h8 LocalStar.Cliff.invS LocalStar.Cliff.u1 LocalStar.Cliff.u2
  LocalStar.Cliff.valu LocalStar.Cliff.invH LocalStar.Cliff.haddG LocalStar.Cliff.hsmulG
  LocalStar.Cliff.honeG LocalStar.Cliff.hIG LocalStar.Cliff.hJG LocalStar.Cliff.hKG
  LocalStar.Cliff.sk LocalStar.Cliff.valK LocalStar.Cliff.hzeroW LocalStar.Cliff.honeW
  LocalStar.Cliff.hIW LocalStar.Cliff.hJW LocalStar.Cliff.hKW LocalStar.Cliff.haddW
  LocalStar.Cliff.hsmulW LocalStar.Cliff.kemb LocalStar.Cliff.kaddW LocalStar.Cliff.knegW
  LocalStar.Cliff.kmulW LocalStar.Cliff.kzeroW LocalStar.Cliff.koneW LocalStar.Cliff.kinvW
  LocalStar.Cliff.checkK LocalStar.Cliff.kx LocalStar.Cliff.ky LocalStar.Cliff.kz
  LocalStar.Cliff.kf LocalStar.Cliff.valKW LocalStar.Cliff.sEv LocalStar.Cliff.packE
  LocalStar.Cliff.comIG LocalStar.Cliff.comJG LocalStar.Cliff.hnegG LocalStar.Cliff.hnegW
  LocalStar.Cliff.hamStdG LocalStar.Cliff.checkH LocalStar.Cliff.kf16 LocalStar.Cliff.quatHG
  LocalStar.Cliff.quatH LocalStar.Cliff.lsComm LocalStar.Cliff.PureW LocalStar.Cliff.uInv
  LocalStar.Cliff.conjU LocalStar.Cliff.conjB LocalStar.opSmul LocalStar.r4 LocalStar.r4b
  LocalStar.r4e LocalStar.tri LocalStar.j1 LocalStar.j2 LocalStar.j3 LocalStar.j4 LocalStar.j5
  LocalStar.j6 LocalStar.LieGen LocalStar.LinSpan LocalStar.FirstComm LocalStar.RespFam
  LocalStar.utri LocalStar.selOne LocalStar.selTwo

-- Task 36: linear derivations of the oriented Zorn product (completeness, fourteen-parameter Lie algebra) -- every Task 36 declaration (generated by tools/gen_task36_lists.py)
#local_star_require
  LocalStar.Zorn.cA_zero_leib LocalStar.Zorn.cA_zero_add LocalStar.Zorn.cA_zero_smul
  LocalStar.Zorn.cA_smul_add LocalStar.Zorn.cA_neg_add LocalStar.Zorn.cA_smul_comm
  LocalStar.Zorn.cA_neg_eq_smul LocalStar.Zorn.cA_neg_leib LocalStar.Zorn.cA_smul_leib
  LocalStar.Zorn.cA_smul_smul LocalStar.Zorn.cA_comm_leib LocalStar.Zorn.cA_jacobi
  LocalStar.Zorn.cA_comm_anti LocalStar.Zorn.cA_comm_self LocalStar.Zorn.cA_comm_addL
  LocalStar.Zorn.cA_comm_smulL LocalStar.Zorn.smulZ_addZ LocalStar.Zorn.negZ_addZ
  LocalStar.Zorn.negZ_eq_smul LocalStar.Zorn.smulZ_negZ LocalStar.Zorn.smulZ_smulZ_comm
  LocalStar.Zorn.addZ_zeroZ_self LocalStar.Zorn.smulZ_zeroZ LocalStar.Zorn.map_negZ
  LocalStar.Zorn.cA_famG_add LocalStar.Zorn.cA_famG_smul LocalStar.Zorn.derivFam_map_add
  LocalStar.Zorn.derivFam_map_smul LocalStar.Zorn.derivFam_linearDerivation
  LocalStar.Zorn.linearDerivation_zero LocalStar.Zorn.linearDerivation_add
  LocalStar.Zorn.linearDerivation_neg LocalStar.Zorn.linearDerivation_smul
  LocalStar.Zorn.linearDerivation_commD LocalStar.Zorn.commD_antisymm LocalStar.Zorn.commD_self
  LocalStar.Zorn.commD_add_left LocalStar.Zorn.commD_add_right LocalStar.Zorn.commD_smul_left
  LocalStar.Zorn.commD_smul_right LocalStar.Zorn.commD_jacobi LocalStar.Zorn.map_lin8
  LocalStar.Zorn.toZ8_apply LocalStar.Zorn.leibG LocalStar.Zorn.oneG LocalStar.Zorn.lc_eval
  LocalStar.Zorn.lc_sound LocalStar.Zorn.z8_ext' LocalStar.Zorn.col_a_eq LocalStar.Zorn.col_x1_eq
  LocalStar.Zorn.col_x2_eq LocalStar.Zorn.col_x3_eq LocalStar.Zorn.col_l1_eq
  LocalStar.Zorn.col_l2_eq LocalStar.Zorn.col_l3_eq LocalStar.Zorn.col_d_eq LocalStar.Zorn.trace_eq
  LocalStar.Zorn.cB_lin LocalStar.Zorn.eval_get LocalStar.Zorn.get_zero LocalStar.Zorn.valid_of
  LocalStar.Zorn.coord_classification LocalStar.Zorn.inT_add LocalStar.Zorn.inT_smul
  LocalStar.Zorn.mat_sOfDer LocalStar.Zorn.traceZero_sOfDer
  LocalStar.Zorn.eq_derivFam_of_linearDerivation LocalStar.Zorn.linearDerivation_complete
  LocalStar.Zorn.linearDerivation_unique LocalStar.Zorn.DerParam.ext'
  LocalStar.Zorn.DerParam.der_linear LocalStar.Zorn.LinDer.ext' LocalStar.Zorn.toLinDer_paramsOf
  LocalStar.Zorn.paramsOf_toLinDer LocalStar.Zorn.linearDerivation_existsUnique
  LocalStar.Zorn.cC_add LocalStar.Zorn.cC_neg LocalStar.Zorn.cC_smul LocalStar.Zorn.cC_zero
  LocalStar.Zorn.cC_bracket LocalStar.Zorn.mat_bracket LocalStar.Zorn.cx_bracket_a
  LocalStar.Zorn.cx_bracket_b LocalStar.Zorn.cx_bracket_c LocalStar.Zorn.cl_bracket_a
  LocalStar.Zorn.cl_bracket_b LocalStar.Zorn.cl_bracket_c LocalStar.Zorn.DerParam.der_add
  LocalStar.Zorn.DerParam.der_neg LocalStar.Zorn.DerParam.der_smul LocalStar.Zorn.DerParam.der_zero
  LocalStar.Zorn.DerParam.der_bracket LocalStar.Zorn.DerParam.der_inj
  LocalStar.Zorn.DerParam.bracket_jacobi LocalStar.Zorn.DerParam.bracket_antisymm
  LocalStar.Zorn.DerParam.bracket_self LocalStar.Zorn.DerParam.bracket_add_left
  LocalStar.Zorn.DerParam.bracket_add_right LocalStar.Zorn.DerParam.bracket_smul_left
  LocalStar.Zorn.DerParam.bracket_smul_right LocalStar.Zorn.toLinDer_add
  LocalStar.Zorn.toLinDer_neg LocalStar.Zorn.toLinDer_smul LocalStar.Zorn.toLinDer_zero
  LocalStar.Zorn.toLinDer_bracket LocalStar.Zorn.toLinDer_inj LocalStar.Zorn.paramsOf_add
  LocalStar.Zorn.paramsOf_smul LocalStar.Zorn.paramsOf_bracket LocalStar.Zorn.cC_mvunit
  LocalStar.Zorn.mat_linOfMat LocalStar.Zorn.traceZero_ofC14 LocalStar.Zorn.toC14_ofC14
  LocalStar.Zorn.ofC14_toC14 LocalStar.Zorn.toC14_add LocalStar.Zorn.toC14_smul
  LocalStar.Zorn.toC14_injective LocalStar.Zorn.linDer_classification
  LocalStar.Zorn.LinearDerivation LocalStar.Zorn.zeroDer LocalStar.Zorn.addDer
  LocalStar.Zorn.negDer LocalStar.Zorn.smulDer LocalStar.Zorn.sh8 LocalStar.Zorn.o1
  LocalStar.Zorn.o2 LocalStar.Zorn.o3 LocalStar.Zorn.o4 LocalStar.Zorn.o5 LocalStar.Zorn.o6
  LocalStar.Zorn.o7 LocalStar.Zorn.o8 LocalStar.Zorn.o9 LocalStar.Zorn.o10 LocalStar.Zorn.t0
  LocalStar.Zorn.t1 LocalStar.Zorn.t2 LocalStar.Zorn.t3 LocalStar.Zorn.t4 LocalStar.Zorn.t5
  LocalStar.Zorn.t6 LocalStar.Zorn.t7 LocalStar.Zorn.t8 LocalStar.Zorn.t9 LocalStar.Zorn.tc
  LocalStar.Zorn.zP LocalStar.Zorn.flatZ LocalStar.Zorn.valT LocalStar.Zorn.valFZ
  LocalStar.Zorn.sWf LocalStar.Zorn.scf LocalStar.Zorn.colsOf LocalStar.Zorn.Sel
  LocalStar.Zorn.Sel.get LocalStar.Zorn.symA LocalStar.Zorn.uA LocalStar.Zorn.uX1
  LocalStar.Zorn.uX2 LocalStar.Zorn.uX3 LocalStar.Zorn.uL1 LocalStar.Zorn.uL2 LocalStar.Zorn.uL3
  LocalStar.Zorn.uD LocalStar.Zorn.Eqn LocalStar.Zorn.Eqn.lhs LocalStar.Zorn.Eqn.rhs
  LocalStar.Zorn.lcL LocalStar.Zorn.lcR LocalStar.Zorn.symMat LocalStar.Zorn.famS
  LocalStar.Zorn.expA LocalStar.Zorn.evZZ LocalStar.Zorn.matOf LocalStar.Zorn.sP
  LocalStar.Zorn.valA LocalStar.Zorn.inT LocalStar.Zorn.sOfDer LocalStar.Zorn.nuOfDer
  LocalStar.Zorn.beOfDer LocalStar.Zorn.DerParam LocalStar.Zorn.DerParam.der LocalStar.Zorn.LinDer
  LocalStar.Zorn.toLinDer LocalStar.Zorn.paramsOf LocalStar.Zorn.DerParam.add
  LocalStar.Zorn.DerParam.neg LocalStar.Zorn.DerParam.smul LocalStar.Zorn.DerParam.zero
  LocalStar.Zorn.DerParam.bracket LocalStar.Zorn.w17 LocalStar.Zorn.w18 LocalStar.Zorn.w19
  LocalStar.Zorn.w20 LocalStar.Zorn.w21 LocalStar.Zorn.w22 LocalStar.Zorn.w23 LocalStar.Zorn.w24
  LocalStar.Zorn.w25 LocalStar.Zorn.w26 LocalStar.Zorn.w27 LocalStar.Zorn.w28 LocalStar.Zorn.w29
  LocalStar.Zorn.pN1 LocalStar.Zorn.pN2 LocalStar.Zorn.pN3 LocalStar.Zorn.pB1 LocalStar.Zorn.pB2
  LocalStar.Zorn.pB3 LocalStar.Zorn.qN1 LocalStar.Zorn.qN2 LocalStar.Zorn.qN3 LocalStar.Zorn.qB1
  LocalStar.Zorn.qB2 LocalStar.Zorn.qB3 LocalStar.Zorn.sMP LocalStar.Zorn.sMQ LocalStar.Zorn.sMP0
  LocalStar.Zorn.sMQ0 LocalStar.Zorn.cS LocalStar.Zorn.valPQ LocalStar.Zorn.famP
  LocalStar.Zorn.famQ LocalStar.Zorn.famP0 LocalStar.Zorn.famQ0 LocalStar.Zorn.brMG
  LocalStar.Zorn.LinDer.add LocalStar.Zorn.LinDer.neg LocalStar.Zorn.LinDer.smul
  LocalStar.Zorn.LinDer.zero LocalStar.Zorn.LinDer.bracket LocalStar.Zorn.C14
  LocalStar.Zorn.C14.add LocalStar.Zorn.C14.smul LocalStar.Zorn.linOfMat LocalStar.Zorn.matOfC14
  LocalStar.Zorn.toC14 LocalStar.Zorn.ofC14

-- Task 37: split G2 root data of the complete Zorn derivation algebra -- every Task 37 declaration (generated by tools/gen_task37_lists.py)
#local_star_require
  LocalStar.Zorn.G14.ext' LocalStar.Zorn.cd_ofG LocalStar.Zorn.toC14_eq_of_cd LocalStar.Zorn.ofG_cd
  LocalStar.Zorn.cd_inj LocalStar.Zorn.cd_add LocalStar.Zorn.cd_smul LocalStar.Zorn.cd_neg
  LocalStar.Zorn.cd_zero LocalStar.Zorn.mat_eq_matG LocalStar.Zorn.cd_bracket
  LocalStar.Zorn.evG_of_check LocalStar.Zorn.evG_brG LocalStar.Zorn.evG_addG14
  LocalStar.Zorn.evG_sX LocalStar.Zorn.evG_sY LocalStar.Zorn.zq_add LocalStar.Zorn.zq_mul
  LocalStar.Zorn.zq_zero LocalStar.Zorn.zq_one LocalStar.Zorn.zq_injective LocalStar.Zorn.zq_neg
  LocalStar.Zorn.zq_ne_zero LocalStar.Zorn.zq_eval LocalStar.Zorn.mapZ_evG LocalStar.Zorn.mapZ_inj
  LocalStar.Zorn.mapZ_brG LocalStar.Zorn.mapZ_smul LocalStar.Zorn.mapZ_add
  LocalStar.Zorn.beqG_sound LocalStar.Zorn.G14.ext_coord LocalStar.Zorn.cd_basis
  LocalStar.Zorn.mapZ_unitZ LocalStar.Zorn.cd_basis_Z LocalStar.Zorn.mat_basis
  LocalStar.Zorn.mat_basis_h1 LocalStar.Zorn.mat_basis_h2 LocalStar.Zorn.c_lcomb
  LocalStar.Zorn.cd_lcomb LocalStar.Zorn.coordG_coefTuple LocalStar.Zorn.coef_lcomb
  LocalStar.Zorn.lcomb_coef LocalStar.Zorn.lcomb_inj LocalStar.Zorn.basis_spans_unique
  LocalStar.Zorn.cd_cartan LocalStar.Zorn.mat_cartan LocalStar.Zorn.mat_cartan_h3
  LocalStar.Zorn.inCartan_cartan LocalStar.Zorn.inCartan_iff LocalStar.Zorn.cartan_inj
  LocalStar.Zorn.cartan_eq_comb LocalStar.Zorn.cartan_add LocalStar.Zorn.cartan_smul
  LocalStar.Zorn.c_cartan_comm LocalStar.Zorn.cartan_bracket_cartan
  LocalStar.Zorn.cartan_subalgebra LocalStar.Zorn.natCastWith_eval LocalStar.Zorn.zG_eval
  LocalStar.Zorn.zG_eq_zq LocalStar.Zorn.Wt.ext' LocalStar.Zorn.wtZ_inj LocalStar.Zorn.wvG_eq
  LocalStar.Zorn.wev_one_zero LocalStar.Zorn.wev_zero_one LocalStar.Zorn.wev_zeroWt
  LocalStar.Zorn.wtZ_z0 LocalStar.Zorn.c_adH LocalStar.Zorn.coordG_smul LocalStar.Zorn.coordG_adHG
  LocalStar.Zorn.wvG_eval LocalStar.Zorn.evG_adHG LocalStar.Zorn.cd_adH LocalStar.Zorn.coord_adH
  LocalStar.Zorn.rootSpace_iff_coord LocalStar.Zorn.wt_eq_of_coord LocalStar.Zorn.coord_zero_of_ne
  LocalStar.Zorn.rcode_inj LocalStar.Zorn.rcode_ne_zero LocalStar.Zorn.rootWt_injective
  LocalStar.Zorn.rootWt_ne_zero LocalStar.Zorn.wcode_eq_root LocalStar.Zorn.coordG_unit_root
  LocalStar.Zorn.rootSpace_rootVec LocalStar.Zorn.rootVec_ne_zero LocalStar.Zorn.rootSpace_root_iff
  LocalStar.Zorn.h3_eq LocalStar.Zorn.wev_rootWt_poly LocalStar.Zorn.c_wt_e12
  LocalStar.Zorn.bracket_cartan_e12 LocalStar.Zorn.c_wt_e13 LocalStar.Zorn.bracket_cartan_e13
  LocalStar.Zorn.c_wt_e21 LocalStar.Zorn.bracket_cartan_e21 LocalStar.Zorn.c_wt_e23
  LocalStar.Zorn.bracket_cartan_e23 LocalStar.Zorn.c_wt_e31 LocalStar.Zorn.bracket_cartan_e31
  LocalStar.Zorn.c_wt_e32 LocalStar.Zorn.bracket_cartan_e32 LocalStar.Zorn.c_wt_v1
  LocalStar.Zorn.bracket_cartan_v1 LocalStar.Zorn.c_wt_v2 LocalStar.Zorn.bracket_cartan_v2
  LocalStar.Zorn.c_wt_v3 LocalStar.Zorn.bracket_cartan_v3 LocalStar.Zorn.c_wt_w1
  LocalStar.Zorn.bracket_cartan_w1 LocalStar.Zorn.c_wt_w2 LocalStar.Zorn.bracket_cartan_w2
  LocalStar.Zorn.c_wt_w3 LocalStar.Zorn.bracket_cartan_w3 LocalStar.Zorn.smul_zero_left
  LocalStar.Zorn.rootSpace_zero_iff LocalStar.Zorn.centralizer_cartan LocalStar.Zorn.coordG_constG
  LocalStar.Zorn.rootSpace_other LocalStar.Zorn.exists_coord_ne LocalStar.Zorn.weights_exact
  LocalStar.Zorn.c_rootPart LocalStar.Zorn.cd_rootPart LocalStar.Zorn.coordG_add
  LocalStar.Zorn.coord_decomp LocalStar.Zorn.root_decomposition
  LocalStar.Zorn.root_decomposition_unique LocalStar.Zorn.decomposition_summands
  LocalStar.Zorn.c_jacobiH LocalStar.Zorn.cartan_bracket_leibniz LocalStar.Zorn.smul_add_scalar
  LocalStar.Zorn.wev_add LocalStar.Zorn.rootSpace_bracket LocalStar.Zorn.cd_ofZel
  LocalStar.Zorn.ofZel_inj LocalStar.Zorn.ofZel_bracket LocalStar.Zorn.ofZel_smul
  LocalStar.Zorn.ofZel_add LocalStar.Zorn.basis_eq_ofZel LocalStar.Zorn.rootVec_eq_ofZel
  LocalStar.Zorn.ofZel_zero LocalStar.Zorn.ofZel_cartan LocalStar.Zorn.basis_bracket
  LocalStar.Zorn.zq_z0 LocalStar.Zorn.zq_P1 LocalStar.Zorn.zq_M1 LocalStar.Zorn.zq_P2
  LocalStar.Zorn.zq_M2 LocalStar.Zorn.zq_M3 LocalStar.Zorn.mem_allR LocalStar.Zorn.wtZ_add
  LocalStar.Zorn.addRule_table LocalStar.Zorn.addRuleOK_true LocalStar.Zorn.bool_or_left
  LocalStar.Zorn.bool_and_not LocalStar.Zorn.rootAdd_root LocalStar.Zorn.rootAdd_zero
  LocalStar.Zorn.opp_table LocalStar.Zorn.beqG_refl LocalStar.Zorn.rootAdd_opposite
  LocalStar.Zorn.opp_opp LocalStar.Zorn.rcode_opp LocalStar.Zorn.rootWt_opp
  LocalStar.Zorn.rootWt_add_opp LocalStar.Zorn.wev_alpha LocalStar.Zorn.wev_beta
  LocalStar.Zorn.wtZ_zsm LocalStar.Zorn.lin_eq LocalStar.Zorn.rootWt_of_lin
  LocalStar.Zorn.positive_roots LocalStar.Zorn.pos_or_neg LocalStar.Zorn.int_bracket
  LocalStar.Zorn.corootA_int LocalStar.Zorn.corootB_int LocalStar.Zorn.corootA_eq
  LocalStar.Zorn.corootB_eq LocalStar.Zorn.rootEval_cartan LocalStar.Zorn.zq_eq_of
  LocalStar.Zorn.rootEval_int LocalStar.Zorn.cartan_matrix LocalStar.Zorn.coroot_normalized
  LocalStar.Zorn.corootA_ofZel LocalStar.Zorn.corootB_ofZel LocalStar.Zorn.coroot_rel
  LocalStar.Zorn.chevalley_relations LocalStar.Zorn.adPow_ofZel LocalStar.Zorn.ofZel_eq_zero
  LocalStar.Zorn.ofZel_ne_zero LocalStar.Zorn.serre_e LocalStar.Zorn.serre_f
  LocalStar.Zorn.serre_mixed LocalStar.Zorn.smul_smul' LocalStar.Zorn.smul_one'
  LocalStar.Zorn.gen_of_smul LocalStar.Zorn.gen_root_of_int LocalStar.Zorn.generation_positive
  LocalStar.Zorn.generation_negative LocalStar.Zorn.gen_mono LocalStar.Zorn.gen_lcomb
  LocalStar.Zorn.generation_all LocalStar.Zorn.cartan_subalgebra_props LocalStar.Zorn.ideal_of_smul
  LocalStar.Zorn.neg_eq_smul LocalStar.Zorn.ideal_bracket_left LocalStar.Zorn.ideal_lmul_int
  LocalStar.Zorn.ideal_unit_of LocalStar.Zorn.ideal_lcomb LocalStar.Zorn.ideal_all_of_basis
  LocalStar.Zorn.ideal_all_of_V1 LocalStar.Zorn.ideal_root_of_eval LocalStar.Zorn.wev_v1
  LocalStar.Zorn.wev_v2 LocalStar.Zorn.ideal_all_of_cartan LocalStar.Zorn.coroot_nonzero
  LocalStar.Zorn.brZ_opp_cartan LocalStar.Zorn.ideal_all_of_root LocalStar.Zorn.wev_selC
  LocalStar.Zorn.selC_eq LocalStar.Zorn.kill_coord LocalStar.Zorn.killSeq_coord
  LocalStar.Zorn.killSeq_mem LocalStar.Zorn.isolate_coord LocalStar.Zorn.mem_allB
  LocalStar.Zorn.killTable LocalStar.Zorn.isoOK_true LocalStar.Zorn.isoFactor_ne
  LocalStar.Zorn.isoFactor_eq LocalStar.Zorn.isolate_mem LocalStar.Zorn.derParam_simple
  LocalStar.Zorn.derParam_nonabelian LocalStar.Zorn.phaseD_gate LocalStar.Zorn.G14
  LocalStar.Zorn.matG LocalStar.Zorn.brMat LocalStar.Zorn.brG LocalStar.Zorn.addG14
  LocalStar.Zorn.smulG14 LocalStar.Zorn.negG14 LocalStar.Zorn.constG LocalStar.Zorn.gL
  LocalStar.Zorn.cd LocalStar.Zorn.ofG LocalStar.Zorn.symG LocalStar.Zorn.q14 LocalStar.Zorn.q28
  LocalStar.Zorn.sX LocalStar.Zorn.sY LocalStar.Zorn.sH1 LocalStar.Zorn.sH2 LocalStar.Zorn.valG14q
  LocalStar.Zorn.evG LocalStar.Zorn.checkG LocalStar.Zorn.zq LocalStar.Zorn.mapZ
  LocalStar.Zorn.beqG LocalStar.Zorn.R12 LocalStar.Zorn.B14 LocalStar.Zorn.coordG
  LocalStar.Zorn.unitG LocalStar.Zorn.basis LocalStar.Zorn.unitZ LocalStar.Zorn.lcombG
  LocalStar.Zorn.lcomb LocalStar.Zorn.sA LocalStar.Zorn.coefTuple LocalStar.Zorn.coef
  LocalStar.Zorn.cartanG LocalStar.Zorn.cartan LocalStar.Zorn.InCartan LocalStar.Zorn.z0
  LocalStar.Zorn.zP1 LocalStar.Zorn.zM1 LocalStar.Zorn.zP2 LocalStar.Zorn.zM2 LocalStar.Zorn.zG
  LocalStar.Zorn.wvG LocalStar.Zorn.Wt LocalStar.Zorn.wev LocalStar.Zorn.Wt.zero
  LocalStar.Zorn.Wt.add LocalStar.Zorn.Wt.neg LocalStar.Zorn.wtZ LocalStar.Zorn.rcode
  LocalStar.Zorn.adHG LocalStar.Zorn.wcode LocalStar.Zorn.rootWt LocalStar.Zorn.rootVec
  LocalStar.Zorn.rootSpace LocalStar.Zorn.B14.isRoot LocalStar.Zorn.rootPart
  LocalStar.Zorn.rootPartG LocalStar.Zorn.joinC LocalStar.Zorn.sC LocalStar.Zorn.sHc
  LocalStar.Zorn.ofZel LocalStar.Zorn.brZ LocalStar.Zorn.z3 LocalStar.Zorn.zM3 LocalStar.Zorn.allR
  LocalStar.Zorn.zadd LocalStar.Zorn.addRuleOK LocalStar.Zorn.oppOK LocalStar.Zorn.opp
  LocalStar.Zorn.zneg LocalStar.Zorn.alphaW LocalStar.Zorn.betaW LocalStar.Zorn.Wt.zsmul
  LocalStar.Zorn.zsm LocalStar.Zorn.zlin LocalStar.Zorn.isPos LocalStar.Zorn.eA LocalStar.Zorn.eB
  LocalStar.Zorn.fA LocalStar.Zorn.fB LocalStar.Zorn.corootA LocalStar.Zorn.corootB
  LocalStar.Zorn.rootEval LocalStar.Zorn.adPow LocalStar.Zorn.adPowZ LocalStar.Zorn.n2
  LocalStar.Zorn.n3 LocalStar.Zorn.n4 LocalStar.Zorn.Gen LocalStar.Zorn.posGens
  LocalStar.Zorn.negGens LocalStar.Zorn.allGens LocalStar.Zorn.IsIdeal LocalStar.Zorn.selC
  LocalStar.Zorn.selZ LocalStar.Zorn.killOp LocalStar.Zorn.killSeq LocalStar.Zorn.prodK
  LocalStar.Zorn.others LocalStar.Zorn.isolate LocalStar.Zorn.isoFactor LocalStar.Zorn.allB
  LocalStar.Zorn.isoOK

-- Task 38: the actual historical response image in the transverse Lie algebra -- every Task 38 declaration (generated by tools/gen_task38_lists.py)
#local_star_require
  LocalStar.HistLie.histT_skew LocalStar.HistLie.histT_traceZero LocalStar.HistLie.histJ_cwedge
  LocalStar.HistLie.dot_projS_inS LocalStar.HistLie.ttT_cwedge_projS LocalStar.HistLie.histT_eq_adQ
  LocalStar.HistLie.c_dot_ofP LocalStar.HistLie.dot_ofP LocalStar.HistLie.pc1_tP
  LocalStar.HistLie.pc2_tP LocalStar.HistLie.pc3_tP LocalStar.HistLie.pc1_cross_tP
  LocalStar.HistLie.pc2_cross_tP LocalStar.HistLie.pc3_cross_tP LocalStar.HistLie.c12_1
  LocalStar.HistLie.c12_2 LocalStar.HistLie.c12_3 LocalStar.HistLie.c13_1 LocalStar.HistLie.c13_2
  LocalStar.HistLie.c13_3 LocalStar.HistLie.c23_1 LocalStar.HistLie.c23_2 LocalStar.HistLie.c23_3
  LocalStar.HistLie.hvec12 LocalStar.HistLie.hvec13 LocalStar.HistLie.hvec23
  LocalStar.HistLie.histT_q12 LocalStar.HistLie.histT_q13 LocalStar.HistLie.histT_q23
  LocalStar.HistLie.c14_1 LocalStar.HistLie.c14_2 LocalStar.HistLie.c14_3 LocalStar.HistLie.c24_1
  LocalStar.HistLie.c24_2 LocalStar.HistLie.c24_3 LocalStar.HistLie.c34_1 LocalStar.HistLie.c34_2
  LocalStar.HistLie.c34_3 LocalStar.HistLie.hvec14 LocalStar.HistLie.hvec24
  LocalStar.HistLie.hvec34 LocalStar.HistLie.histT_q14 LocalStar.HistLie.histT_q24
  LocalStar.HistLie.histT_q34 LocalStar.HistLie.histT_opposite LocalStar.HistLie.pairSel_self
  LocalStar.HistLie.histJ_self LocalStar.HistLie.histT_self LocalStar.HistLie.vecOf_zeroL_pc1
  LocalStar.HistLie.vecOf_zeroL_pc2 LocalStar.HistLie.adQ_ne_zeroL LocalStar.HistLie.h2_ne_zero
  LocalStar.HistLie.neg_h2_ne_zero LocalStar.HistLie.negL_ne_zeroL LocalStar.HistLie.histT_q12_ne
  LocalStar.HistLie.histT_q13_ne LocalStar.HistLie.histT_q14_ne LocalStar.HistLie.histT_q23_ne
  LocalStar.HistLie.histT_q24_ne LocalStar.HistLie.histT_q34_ne LocalStar.HistLie.histT_ne_zeroL
  LocalStar.HistLie.histT_eq_zero_iff LocalStar.HistLie.hcomb_eq LocalStar.HistLie.pc1_vcomb
  LocalStar.HistLie.pc2_vcomb LocalStar.HistLie.pc3_vcomb LocalStar.HistLie.cs_1
  LocalStar.HistLie.cs_2 LocalStar.HistLie.cs_3 LocalStar.HistLie.cu_a LocalStar.HistLie.cu_b
  LocalStar.HistLie.cu_c LocalStar.HistLie.hist_span LocalStar.HistLie.hist_coeff_unique
  LocalStar.HistLie.hcomb_skew LocalStar.HistLie.hist_basis LocalStar.HistLie.coef_zeroL
  LocalStar.HistLie.hist_independent LocalStar.HistLie.skewT_zeroL LocalStar.HistLie.skewT_addL
  LocalStar.HistLie.skewT_smulL LocalStar.HistLie.histSpan_skew LocalStar.HistLie.histSpan_hcomb
  LocalStar.HistLie.histSpan_iff LocalStar.HistLie.pc1_fTa LocalStar.HistLie.pc2_fTa
  LocalStar.HistLie.pc3_fTa LocalStar.HistLie.pc1_fTb LocalStar.HistLie.pc2_fTb
  LocalStar.HistLie.pc3_fTb LocalStar.HistLie.pc1_fTc LocalStar.HistLie.pc2_fTc
  LocalStar.HistLie.pc3_fTc LocalStar.HistLie.cx_crossO_a LocalStar.HistLie.cx_crossO_b
  LocalStar.HistLie.cx_crossO_c LocalStar.HistLie.mat_adQ_one LocalStar.HistLie.cm12
  LocalStar.HistLie.cm13 LocalStar.HistLie.cm23 LocalStar.HistLie.mat_histT_q12
  LocalStar.HistLie.mat_histT_q13 LocalStar.HistLie.mat_histT_q23 LocalStar.HistLie.cc12_1
  LocalStar.HistLie.cc12_2 LocalStar.HistLie.cc12_3 LocalStar.HistLie.cc14_1
  LocalStar.HistLie.cc14_2 LocalStar.HistLie.cc14_3 LocalStar.HistLie.histT_q12_hcomb
  LocalStar.HistLie.coef_histT_q12 LocalStar.HistLie.histT_q14_hcomb
  LocalStar.HistLie.histT_q14_not_multiple LocalStar.HistLie.histSpan_commL
  LocalStar.HistLie.eq_half LocalStar.HistLie.cb1_l1 LocalStar.HistLie.cb1_l2
  LocalStar.HistLie.cb1_l3 LocalStar.HistLie.cb1_r1 LocalStar.HistLie.cb1_r2
  LocalStar.HistLie.cb1_r3 LocalStar.HistLie.cb2_l1 LocalStar.HistLie.cb2_l2
  LocalStar.HistLie.cb2_l3 LocalStar.HistLie.cb2_r1 LocalStar.HistLie.cb2_r2
  LocalStar.HistLie.cb2_r3 LocalStar.HistLie.cb3_l1 LocalStar.HistLie.cb3_l2
  LocalStar.HistLie.cb3_l3 LocalStar.HistLie.cb3_r1 LocalStar.HistLie.cb3_r2
  LocalStar.HistLie.cb3_r3 LocalStar.HistLie.bracket_12_13 LocalStar.HistLie.bracket_12_23
  LocalStar.HistLie.bracket_13_23 LocalStar.HistLie.histT_hvec LocalStar.HistLie.histT_bracket_quat
  LocalStar.HistLie.adQ_addT LocalStar.HistLie.histT_bracket_unscaled
  LocalStar.HistLie.bracket_12_13_ne LocalStar.HistLie.histT_unscaled_ne
  LocalStar.HistLie.c_fam_zero LocalStar.HistLie.derivFam_zero_zero LocalStar.HistLie.histDer_der
  LocalStar.HistLie.histSpan_linearDerivation LocalStar.HistLie.histDer_injective
  LocalStar.HistLie.derivZ_hist_injective LocalStar.HistLie.precD_zeroD
  LocalStar.HistLie.negD_zeroD LocalStar.HistLie.addD_zeroD LocalStar.HistLie.smulD_zeroD
  LocalStar.HistLie.crossTT_zeroT LocalStar.HistLie.crossDD_zeroD LocalStar.HistLie.linT_zeroT
  LocalStar.HistLie.c_sMat_zeroNu LocalStar.HistLie.sOf_zeroT LocalStar.HistLie.addL_zeroL
  LocalStar.HistLie.negL_zeroL LocalStar.HistLie.addT_zeroT LocalStar.HistLie.smulT_zeroT
  LocalStar.HistLie.negT_zeroT LocalStar.HistLie.histDer_bracket LocalStar.HistLie.histDer_commD
  LocalStar.HistLie.histImage_iff LocalStar.HistLie.histImage_bracket
  LocalStar.HistLie.histImage_add LocalStar.HistLie.histImage_smul
  LocalStar.HistLie.histImage_coords LocalStar.HistLie.pc1_u1' LocalStar.HistLie.u1_ne_zeroT
  LocalStar.HistLie.histImage_proper_nu LocalStar.HistLie.histImage_proper_S
  LocalStar.HistLie.pc3_H12_u1 LocalStar.HistLie.histImage_not_ideal LocalStar.HistLie.cact_cmulC
  LocalStar.HistLie.cact_ccommC LocalStar.HistLie.cmulC_skew_swap LocalStar.HistLie.ccommC_skew
  LocalStar.HistLie.negV_eq_smul LocalStar.HistLie.projS_negV LocalStar.HistLie.c_rearr
  LocalStar.HistLie.proj_defect LocalStar.HistLie.blockLT_skew LocalStar.HistLie.c_defect
  LocalStar.HistLie.defect_skew LocalStar.HistLie.defect_skew_adQ LocalStar.HistLie.ltA_cwedge_val
  LocalStar.HistLie.ltT'_eq_tP LocalStar.HistLie.c_wit LocalStar.HistLie.pc1_hist_wit
  LocalStar.HistLie.inv4_ne_zero LocalStar.HistLie.hist_defect_ne LocalStar.HistLie.addL_cancel
  LocalStar.HistLie.hist_not_hom LocalStar.HistLie.ttT_zeroOp LocalStar.HistLie.smulL_zeroL
  LocalStar.HistLie.hist_defect_zero_rev LocalStar.HistLie.hist_hom_rev
  LocalStar.HistLie.histSpan_lieGenT LocalStar.HistLie.histLieGenT_iff
  LocalStar.HistLie.cLieGen_skew LocalStar.HistLie.ttT_opSmul
  LocalStar.HistLie.projCLie_of_histSpan LocalStar.HistLie.projCLie_iff
  LocalStar.HistLie.cLieGen_not_hom LocalStar.HistLie.histJ_comp_lieGen LocalStar.HistLie.histT
  LocalStar.HistLie.tP LocalStar.HistLie.lin4 LocalStar.HistLie.hlH LocalStar.HistLie.x12
  LocalStar.HistLie.x13 LocalStar.HistLie.x23 LocalStar.HistLie.crG1 LocalStar.HistLie.crG2
  LocalStar.HistLie.crG3 LocalStar.HistLie.valH LocalStar.HistLie.x14 LocalStar.HistLie.x24
  LocalStar.HistLie.x34 LocalStar.HistLie.hcomb LocalStar.HistLie.vcomb LocalStar.HistLie.coefA
  LocalStar.HistLie.coefB LocalStar.HistLie.coefC LocalStar.HistLie.HistSpan LocalStar.HistLie.cxa
  LocalStar.HistLie.cxb LocalStar.HistLie.cxc LocalStar.HistLie.cw1 LocalStar.HistLie.cw2
  LocalStar.HistLie.cw3 LocalStar.HistLie.entG LocalStar.HistLie.admG LocalStar.HistLie.qtr
  LocalStar.HistLie.m3q LocalStar.HistLie.int12 LocalStar.HistLie.int13 LocalStar.HistLie.int23
  LocalStar.HistLie.vc1 LocalStar.HistLie.vc2 LocalStar.HistLie.vc3 LocalStar.HistLie.hvec
  LocalStar.HistLie.histDer LocalStar.HistLie.HistImage LocalStar.HistLie.nuWit
  LocalStar.HistLie.sWit LocalStar.HistLie.cmulC LocalStar.HistLie.ccommC LocalStar.HistLie.blockLT
  LocalStar.HistLie.defectL LocalStar.HistLie.ltT' LocalStar.HistLie.ltvG LocalStar.HistLie.aM
  LocalStar.HistLie.aN LocalStar.HistLie.HistLieGenT LocalStar.HistLie.CLieGen
  LocalStar.HistLie.ProjCLie

-- Task 39: the full root-retained response Lie algebra -- every Task 39 declaration (generated by tools/gen_task39_lists.py)
#local_star_require
  LocalStar.FullLie.eIJ_apply LocalStar.FullLie.eIJ_leaf_leaf LocalStar.FullLie.eIJ_leaf_center
  LocalStar.FullLie.eIJ_center_leaf LocalStar.FullLie.eIJ_center_center
  LocalStar.FullLie.pair_incVec LocalStar.FullLie.pair_incVec_self LocalStar.FullLie.pair_incVec_ne
  LocalStar.FullLie.fl_c_m4 LocalStar.FullLie.opMul_eIJ LocalStar.FullLie.ind_single
  LocalStar.FullLie.respR_single LocalStar.FullLie.rI_eq LocalStar.FullLie.cIJ_eq
  LocalStar.FullLie.cIJ_eq_opSub LocalStar.FullLie.fl_c_D LocalStar.FullLie.dIJ_eq
  LocalStar.FullLie.half_two LocalStar.FullLie.fl_c_rec1 LocalStar.FullLie.fl_c_rec2
  LocalStar.FullLie.eIJ_recover LocalStar.FullLie.eJI_recover LocalStar.FullLie.respFam_rI
  LocalStar.FullLie.rI_mem LocalStar.FullLie.cIJ_mem LocalStar.FullLie.dIJ_mem
  LocalStar.FullLie.eIJ_mem LocalStar.FullLie.eIJ_mem_respFam LocalStar.FullLie.rI_mem_respFam
  LocalStar.FullLie.cIJ_mem_respFam LocalStar.FullLie.dIJ_mem_respFam LocalStar.FullLie.lieGen_sumC
  LocalStar.FullLie.ecomb_mem LocalStar.FullLie.ecomb_leaf_leaf LocalStar.FullLie.ecomb_leaf_center
  LocalStar.FullLie.ecomb_center_leaf LocalStar.FullLie.ecomb_center_center
  LocalStar.FullLie.eIJ_independent LocalStar.FullLie.ecomb_injective
  LocalStar.FullLie.colZero_of_symm LocalStar.FullLie.respR_colZero LocalStar.FullLie.respP_colZero
  LocalStar.FullLie.respR_doubleZero LocalStar.FullLie.respP_doubleZero
  LocalStar.FullLie.respFam_doubleZero LocalStar.FullLie.doubleZero_zero
  LocalStar.FullLie.doubleZero_add LocalStar.FullLie.doubleZero_smul
  LocalStar.FullLie.rowZero_opMul LocalStar.FullLie.colZero_opMul LocalStar.FullLie.doubleZero_mul
  LocalStar.FullLie.doubleZero_comm LocalStar.FullLie.lieGen_doubleZero
  LocalStar.FullLie.lieGen_respFam_doubleZero LocalStar.FullLie.rowZero_leaf_center
  LocalStar.FullLie.colZero_center_leaf LocalStar.FullLie.doubleZero_center_center
  LocalStar.FullLie.doubleZero_recon_apply LocalStar.FullLie.doubleZero_recon
  LocalStar.FullLie.comp_ecomb LocalStar.FullLie.lieGen_respFam_iff
  LocalStar.FullLie.ecomb_doubleZero LocalStar.FullLie.singFam_rI LocalStar.FullLie.singFam_respFam
  LocalStar.FullLie.lieGen_mono LocalStar.FullLie.lieGen_singFam_iff
  LocalStar.FullLie.lieGen_singFam_iff_respFam LocalStar.FullLie.coord_bijection
  LocalStar.FullLie.doubleZero_coord_unique LocalStar.FullLie.lieGen_coord_unique
  LocalStar.FullLie.lieGen_respFam_iff_four LocalStar.FullLie.lieGen_singFam_iff_four
  LocalStar.FullLie.children_distinct LocalStar.FullLie.ecomb_four
  LocalStar.FullLie.dimension_sixteen LocalStar.FullLie.gen16_lieGen LocalStar.FullLie.linSpan_sumC
  LocalStar.FullLie.eIJ_span_lt LocalStar.FullLie.eIJ_span16 LocalStar.FullLie.linSpan_gen16_iff
  LocalStar.FullLie.fl_c_summand LocalStar.FullLie.fl_c_zero LocalStar.FullLie.sift_A
  LocalStar.FullLie.sift_B LocalStar.FullLie.sift_C LocalStar.FullLie.gcomb_leaf
  LocalStar.FullLie.fl_c_four LocalStar.FullLie.gcomb_independent LocalStar.FullLie.lt4B_of_lt4
  LocalStar.FullLie.lt4B_irrefl LocalStar.FullLie.lt4B_asym LocalStar.FullLie.gen16_independent
  LocalStar.FullLie.lt4_of_lt4B LocalStar.FullLie.gcomb_linSpan LocalStar.FullLie.mulC_four
  LocalStar.FullLie.commC_four LocalStar.FullLie.mulC_assoc LocalStar.FullLie.mulC_idC
  LocalStar.FullLie.idC_mulC LocalStar.FullLie.mulC_add_left LocalStar.FullLie.mulC_add_right
  LocalStar.FullLie.mulC_smul_left LocalStar.FullLie.mulC_smul_right
  LocalStar.FullLie.mulC_zero_left LocalStar.FullLie.mulC_sub_left
  LocalStar.FullLie.gramG_eq_gramCoord LocalStar.FullLie.mulC_gram LocalStar.FullLie.gram_mulC
  LocalStar.FullLie.starC_eq LocalStar.FullLie.comp_opMul LocalStar.FullLie.comp_opMul_star
  LocalStar.FullLie.comp_comm LocalStar.FullLie.starC_assoc LocalStar.FullLie.starC_add_left
  LocalStar.FullLie.starC_add_right LocalStar.FullLie.starC_smul_left
  LocalStar.FullLie.starC_smul_right LocalStar.FullLie.starComm_starComm_eq
  LocalStar.FullLie.starComm_jacobi LocalStar.FullLie.pivot_ne_zero'
  LocalStar.FullLie.pivot_mul_sInv LocalStar.FullLie.sInv_ne_zero LocalStar.FullLie.fl_c_ginv
  LocalStar.FullLie.one_sub_pivot LocalStar.FullLie.colS_gInv LocalStar.FullLie.rowS_gInv
  LocalStar.FullLie.gram_gInv LocalStar.FullLie.gInv_gram LocalStar.FullLie.phiC_psiC
  LocalStar.FullLie.psiC_phiC LocalStar.FullLie.phiC_add LocalStar.FullLie.phiC_smul
  LocalStar.FullLie.phiC_zero LocalStar.FullLie.phiC_star LocalStar.FullLie.phiC_starComm
  LocalStar.FullLie.PhiZ_comm LocalStar.FullLie.PhiZ_mul LocalStar.FullLie.PhiZ_add
  LocalStar.FullLie.PhiZ_smul LocalStar.FullLie.PhiZ_zero LocalStar.FullLie.PhiZ_PsiZ
  LocalStar.FullLie.PsiZ_PhiZ LocalStar.FullLie.gl_iso LocalStar.FullLie.gl4_iso
  LocalStar.FullLie.sumV_const LocalStar.FullLie.sumV_uDZ_zero LocalStar.FullLie.uDZ_doubleZero
  LocalStar.FullLie.uDZ_mul LocalStar.FullLie.mul_uDZ LocalStar.FullLie.comp_uDZ
  LocalStar.FullLie.uDZ_ne_id LocalStar.FullLie.comp_rI LocalStar.FullLie.fl_c_diag
  LocalStar.FullLie.mulC_comp_rI LocalStar.FullLie.commC_comp_rI LocalStar.FullLie.comp_cIJ_entry
  LocalStar.FullLie.comp_not_hom LocalStar.FullLie.comp_not_hom_four
  LocalStar.FullLie.histJ_starComm LocalStar.Task39Tests.test_pair_four
  LocalStar.Task39Tests.test_R_outer_four LocalStar.Task39Tests.test_C12_four
  LocalStar.Task39Tests.test_D12_four LocalStar.Task39Tests.test_E_recover_four
  LocalStar.Task39Tests.test_leaf_certificate_four LocalStar.Task39Tests.test_all16_in_lieGen
  LocalStar.Task39Tests.test_respP_center_row LocalStar.Task39Tests.test_respP_in_lieGen
  LocalStar.Task39Tests.test_not_span_four LocalStar.Task39Tests.test_ones_not_member
  LocalStar.Task39Tests.test_indep_R LocalStar.Task39Tests.test_indep_RC
  LocalStar.Task39Tests.test_b1 LocalStar.Task39Tests.test_b1_singleton
  LocalStar.Task39Tests.test_b2 LocalStar.FullLie.eIJ LocalStar.FullLie.rI LocalStar.FullLie.cIJ
  LocalStar.FullLie.dIJ LocalStar.FullLie.half LocalStar.FullLie.ecomb LocalStar.FullLie.ColZero
  LocalStar.FullLie.DoubleZero LocalStar.FullLie.SingFam LocalStar.FullLie.Lt4
  LocalStar.FullLie.Gen16 LocalStar.FullLie.gcomb LocalStar.FullLie.lt4B LocalStar.FullLie.mulC
  LocalStar.FullLie.commC LocalStar.FullLie.addC LocalStar.FullLie.smulC LocalStar.FullLie.zeroCO
  LocalStar.FullLie.idC LocalStar.FullLie.rowS LocalStar.FullLie.colS LocalStar.FullLie.gramG
  LocalStar.FullLie.starC LocalStar.FullLie.starComm LocalStar.FullLie.sInv LocalStar.FullLie.gInv
  LocalStar.FullLie.phiC LocalStar.FullLie.psiC LocalStar.FullLie.PhiZ LocalStar.FullLie.PsiZ
  LocalStar.FullLie.uDZ LocalStar.FullLie.idV

-- Task 40: the Lie algebra generated by the center-eliminated responses -- every Task 40 declaration (generated by tools/gen_task40_lists.py)
#local_star_require
  LocalStar.PLie.centerZero_zero LocalStar.PLie.centerZero_add LocalStar.PLie.centerZero_smul
  LocalStar.PLie.centerZero_mul LocalStar.PLie.centerZero_comm LocalStar.PLie.rowZero_zero
  LocalStar.PLie.colSumZero_zero LocalStar.PLie.rowZero_add LocalStar.PLie.colSumZero_add
  LocalStar.PLie.rowZero_smul LocalStar.PLie.colSumZero_smul LocalStar.PLie.rowZero_mul
  LocalStar.PLie.colSumZero_mul LocalStar.PLie.pCarrier_zero LocalStar.PLie.pCarrier_add
  LocalStar.PLie.pCarrier_smul LocalStar.PLie.pCarrier_mul LocalStar.PLie.pCarrier_comm
  LocalStar.PLie.lieGen_pCarrier LocalStar.PLie.respP_centerZero LocalStar.PLie.respP_colSumZero
  LocalStar.PLie.respP_pCarrier LocalStar.PLie.respP_empty_zero LocalStar.PLie.ind_single'
  LocalStar.PLie.cnt_single LocalStar.PLie.respP_single_zero LocalStar.PLie.hf_two
  LocalStar.PLie.two_hf LocalStar.PLie.hf_mul_two LocalStar.PLie.one_sub_hf
  LocalStar.PLie.ind_pairSel LocalStar.PLie.card_pairSel LocalStar.PLie.inv_card_pairSel
  LocalStar.PLie.c_pp1 LocalStar.PLie.c_pp2 LocalStar.PLie.c_pp3 LocalStar.PLie.c_pp4
  LocalStar.PLie.c_pp5 LocalStar.PLie.c_pp6 LocalStar.PLie.tri_child LocalStar.PLie.pP_eq
  LocalStar.PLie.c_m4p LocalStar.PLie.opMul_outer LocalStar.PLie.uv_leaf LocalStar.PLie.pairing_uv
  LocalStar.PLie.c_comm2 LocalStar.PLie.comm_pP LocalStar.PLie.pFam_pCarrier
  LocalStar.PLie.lieGen_pFam_pCarrier LocalStar.PLie.q12 LocalStar.PLie.q13 LocalStar.PLie.q14
  LocalStar.PLie.q23 LocalStar.PLie.q24 LocalStar.PLie.q34 LocalStar.PLie.P12_eq
  LocalStar.PLie.P13_eq LocalStar.PLie.P14_eq LocalStar.PLie.P23_eq LocalStar.PLie.P24_eq
  LocalStar.PLie.P34_eq LocalStar.PLie.C1_eq LocalStar.PLie.C2_eq LocalStar.PLie.C3_eq
  LocalStar.PLie.C9_ext LocalStar.PLie.cert_int LocalStar.PLie.last_of_sum
  LocalStar.PLie.int_recon_leaf LocalStar.PLie.comb9_apply LocalStar.PLie.c_fold2
  LocalStar.PLie.fold2 LocalStar.PLie.comb9_double LocalStar.PLie.pP_pCarrier
  LocalStar.PLie.C1_pCarrier LocalStar.PLie.C2_pCarrier LocalStar.PLie.C3_pCarrier
  LocalStar.PLie.comb9_eq_ops LocalStar.PLie.comb9_pCarrier LocalStar.PLie.recon9
  LocalStar.PLie.cc12 LocalStar.PLie.cc13 LocalStar.PLie.cc14 LocalStar.PLie.cc23
  LocalStar.PLie.cc24 LocalStar.PLie.cc34 LocalStar.PLie.cd1 LocalStar.PLie.cd2 LocalStar.PLie.cd3
  LocalStar.PLie.coef_one LocalStar.PLie.coef_two LocalStar.PLie.coord9_comb9
  LocalStar.PLie.comb9_eq_iff LocalStar.PLie.comb9_injective LocalStar.PLie.comb9_independent
  LocalStar.PLie.gen9_pCarrier LocalStar.PLie.linSpan_pCarrier LocalStar.PLie.comb9_linSpan
  LocalStar.PLie.linSpan_gen9_iff LocalStar.PLie.pFam_pP LocalStar.PLie.gen9_lieGen
  LocalStar.PLie.linSpan_lieGen LocalStar.PLie.lieGen_pFam_iff_pCarrier
  LocalStar.PLie.lieGen_pFam_iff_gen9 LocalStar.PLie.hf_ne_zero LocalStar.PLie.hf_sq_ne_zero
  LocalStar.PLie.pP_offdiag LocalStar.PLie.pP_diag LocalStar.PLie.cV1_23 LocalStar.PLie.cV1_12
  LocalStar.PLie.cV1_13 LocalStar.PLie.cV1_14 LocalStar.PLie.C1_entries LocalStar.PLie.C1_ne_zero
  LocalStar.PLie.opSmul_zero_left LocalStar.PLie.linSpan_pFam_iff LocalStar.PLie.sym_recon
  LocalStar.PLie.skew_recon LocalStar.PLie.pP_symm LocalStar.PLie.cFam_skew
  LocalStar.PLie.linSpan_skew LocalStar.PLie.linSpan_cFam_iff LocalStar.PLie.C1_lieGen_not_linSpan
  LocalStar.PLie.c_decomp LocalStar.PLie.sym_skew_decomp LocalStar.PLie.symPart_symm
  LocalStar.PLie.skewPart_skew LocalStar.PLie.trOp_pCarrier LocalStar.PLie.pCarrier_sub
  LocalStar.PLie.symPart_pCarrier LocalStar.PLie.skewPart_pCarrier LocalStar.PLie.decomp_six_three
  LocalStar.PLie.comp_opMul_cz LocalStar.PLie.comp_comm_cz LocalStar.PLie.comp_row
  LocalStar.PLie.comp_col LocalStar.PLie.cact_const_zero LocalStar.PLie.zero_addV'
  LocalStar.PLie.blockLT_zero LocalStar.PLie.defect_pCarrier LocalStar.PLie.PhiT_comm
  LocalStar.PLie.PhiT_mul LocalStar.PLie.PhiT_add LocalStar.PLie.PhiT_smul LocalStar.PLie.ttT_pe
  LocalStar.PLie.fn_zeroT LocalStar.PLie.sum_delta_four LocalStar.PLie.pe_sum
  LocalStar.PLie.expand_pe LocalStar.PLie.c_lin4 LocalStar.PLie.PhiT_opOfLin
  LocalStar.PLie.opOfLin_pCarrier LocalStar.PLie.opOfLin_PhiT LocalStar.PLie.PhiT_injective
  LocalStar.PLie.gl3_iso LocalStar.PLie.linT_iso LocalStar.PLie.dot_pe LocalStar.PLie.opOfLin_skew
  LocalStar.PLie.skew_iff_skewT LocalStar.PLie.skew_iff_histLieGenT LocalStar.PLie.skewT_image
  LocalStar.PLie.P12_offdiag LocalStar.PLie.P12_not_skewT LocalStar.PLie.pFull_pCarrier
  LocalStar.PLie.colSum_leaf LocalStar.PLie.rowSum_leaf LocalStar.PLie.pFull_mul
  LocalStar.PLie.mul_pFull LocalStar.PLie.pFull_idem LocalStar.PLie.pFull_symm
  LocalStar.PLie.pFull_fix LocalStar.PLie.pFull_kernel LocalStar.PLie.card_single_one
  LocalStar.PLie.pFull_not_unit_doubleZero LocalStar.PLie.pDoubleZero_iff_pCarrier
  LocalStar.PLie.pDoubleZero_doubleZero LocalStar.PLie.pDoubleZero_zero
  LocalStar.PLie.pDoubleZero_add LocalStar.PLie.pDoubleZero_smul LocalStar.PLie.pDoubleZero_mul
  LocalStar.PLie.pDoubleZero_comm LocalStar.PLie.respP_pDoubleZero LocalStar.PLie.lieGen_PFam_iff
  LocalStar.PLie.lieGen_PFam_iff_linSpan LocalStar.PLie.dimension_nine LocalStar.PLie.pFam_respFam
  LocalStar.PLie.lieGen_PFam_respFam LocalStar.PLie.lieGen_PFam_strict
  LocalStar.PLie.lieGen_PFam_doubleZero LocalStar.PLie.lieGen_PFam_gl3
  LocalStar.PLie.lieGen_PFam_defect_zero LocalStar.PLie.lieGen_PFam_unit
  LocalStar.PLie.no_additive_respR_to_respP
  LocalStar.PLie.compressFullToP
  LocalStar.PLie.compressFullToP_pDoubleZero
  LocalStar.PLie.compressFullToP_lieGen
  LocalStar.PLie.compressFullToP_fixed
  LocalStar.PLie.compressFullToP_fixed_iff
  LocalStar.PLie.compressFullToP_idempotent
  LocalStar.PLie.compressFullToP_add
  LocalStar.PLie.compressFullToP_smul
  LocalStar.PLie.compressFullToP_sub
  LocalStar.PLie.compressFullToP_split
  LocalStar.PLie.compressFullToP_residual_kernel
  LocalStar.PLie.compressFullToP_residual_doubleZero
  LocalStar.PLie.compressFullToP_surjective
  LocalStar.PLie.compressFullToP_fullUnit
  LocalStar.PLie.Qfull
  LocalStar.PLie.Qfull_doubleZero
  LocalStar.PLie.fullUnit_split
  LocalStar.PLie.compressFullToP_Qfull_zero
  LocalStar.PLie.compressFullToP_not_identity_on_full
  LocalStar.PLie.mixedPqP
  LocalStar.PLie.fullPDefect
  LocalStar.PLie.a3_compressed_product
  LocalStar.PLie.a3_compressed_mul_split
  LocalStar.PLie.a3_rearr_cert
  LocalStar.PLie.compressFullToP_comm_defect
  LocalStar.PLie.compressFullToP_comm_on_P
  LocalStar.PLie.compressFullToP_not_lie_of_defect_ne
  LocalStar.Task40Tests.singleton_contrast LocalStar.Task40Tests.empty_zero
  LocalStar.Task40Tests.pair_entries LocalStar.Task40Tests.first_commutator
  LocalStar.Task40Tests.three_commutators_independent LocalStar.Task40Tests.six_pairs_independent
  LocalStar.Task40Tests.nested_bracket_center_zero LocalStar.Task40Tests.span_vs_lie
  LocalStar.Task40Tests.strict_control LocalStar.Task40Tests.unit_control
  LocalStar.Task40Tests.projection_gate LocalStar.Task40Tests.skew_image_proper
  LocalStar.Task40Tests.arity_zero_control LocalStar.Task40Tests.arity_one_control
  LocalStar.Task40Tests.arity_two_control LocalStar.PLie.CenterZero LocalStar.PLie.ColSumZero
  LocalStar.PLie.PCarrier LocalStar.PLie.hf LocalStar.PLie.uv LocalStar.PLie.outer
  LocalStar.PLie.pP LocalStar.PLie.vW LocalStar.PLie.PFam LocalStar.PLie.P12 LocalStar.PLie.P13
  LocalStar.PLie.P14 LocalStar.PLie.P23 LocalStar.PLie.P24 LocalStar.PLie.P34 LocalStar.PLie.C1
  LocalStar.PLie.C2 LocalStar.PLie.C3 LocalStar.PLie.uU LocalStar.PLie.V1 LocalStar.PLie.V2
  LocalStar.PLie.V3 LocalStar.PLie.C9 LocalStar.PLie.comb9 LocalStar.PLie.intComb
  LocalStar.PLie.coord9 LocalStar.PLie.yCoord LocalStar.PLie.dP LocalStar.PLie.sel4
  LocalStar.PLie.r1P LocalStar.PLie.r2P LocalStar.PLie.r3P LocalStar.PLie.xP LocalStar.PLie.uP
  LocalStar.PLie.wP LocalStar.PLie.intT LocalStar.PLie.combT LocalStar.PLie.h2P LocalStar.PLie.rho9
  LocalStar.PLie.Gen9 LocalStar.PLie.CFam LocalStar.PLie.trOp LocalStar.PLie.symPart
  LocalStar.PLie.skewPart LocalStar.PLie.PhiT LocalStar.PLie.pe LocalStar.PLie.opOfLin
  LocalStar.PLie.PhiM LocalStar.PLie.PsiM LocalStar.PLie.Pfull LocalStar.PLie.PDoubleZero

-- A3: factorization, nonzero witness and Lie no-go.
#local_star_require
  LocalStar.PLie.a3_mul_outer_left LocalStar.PLie.a3_mul_outer_right_symm LocalStar.PLie.a3_mul_outer_outer
  LocalStar.PLie.a3_mul_outer_left_smul LocalStar.PLie.a3ProjectedInc LocalStar.PLie.a3MixedIncPair
  LocalStar.PLie.a3_singleton_mixed_factor LocalStar.PLie.a3_act_incVec LocalStar.PLie.a3_mixedIncPair_entries
  LocalStar.PLie.a3_qfull_leaf_leaf LocalStar.PLie.a3_qfull_leaf_center LocalStar.PLie.a3_qfull_center_leaf
  LocalStar.PLie.a3_qfull_center_center LocalStar.PLie.a3_scalar_cancel_cert LocalStar.PLie.a3_mixedIncPair_value
  LocalStar.PLie.a3_projectedInc_center LocalStar.PLie.a3_projectedInc_leaf LocalStar.PLie.a3_singleton_mixed_leaf_entry
  LocalStar.PLie.a3_singleton_defect_leaf_entry LocalStar.PLie.a3Quarter LocalStar.PLie.a3_singleton_defect_entry_q12
  LocalStar.PLie.a3Quarter_eq_hf_sq LocalStar.PLie.a3_q12_scalar_poly_cert LocalStar.PLie.a3Quarter_add_self
  LocalStar.PLie.a3_q12_scalar_ne_zero LocalStar.PLie.a3_singleton_defect_entry_ne_zero LocalStar.PLie.a3_singleton_defect_ne_zero
  LocalStar.PLie.compressFullToP_not_lie_singletons LocalStar.PLie.compressFullToP_not_lie_on_full

-- Task 18: closure atlas -- every new Task 18 declaration and every declaration referenced by Local_Star/atlas/*.json
-- (generated by tools/check_closure_atlas.py --write)
#local_star_require
  LocalStar.NumRealBridge.realTriple_fiber LocalStar.NumRealBridge.realTriple_fiber_eq_mk
  LocalStar.NumRealBridge.realTriple_address_not_factor
  LocalStar.NumRealBridge.realTriple_value_factors LocalStar.NumRealBridge.realLength_fiber
  LocalStar.LinInfo.split_image LocalStar.LinInfo.split_addV LocalStar.isLin_eval
  LocalStar.isLin_smul_eval LocalStar.isLin_add' LocalStar.isLin_zero' LocalStar.IsLin2.zero
  LocalStar.isLin_sumC LocalStar.IsLin2.sumC LocalStar.double_dual_repr
  LocalStar.double_dual_unique LocalStar.isLin2_eval LocalStar.evalVec_eval
  LocalStar.Task18Tests.omega_real_fiber LocalStar.Task18Tests.b4_real_collision
  LocalStar.Task18Tests.b2_length_collision LocalStar.Task18Tests.b4_split_image
  LocalStar.Task18Tests.b2_reflexive LocalStar.NumRealBridge.realTriple_collision LocalStar.IsLin2
  LocalStar.evalVec LocalStar.WordAlg.gen Word.IsParent Word.edgeTo LocalStar.WordAlg.gen_injective
  LocalStar.WordAlg.edgeTo_injective Word.nonroot_has_parent Word.root_no_parent
  LocalStar.WordPre.isParent_iff_atom LocalStar.WordAlg.isParent_iff_act Word.parent_unique
  LocalStar.WordAlg.edge_eq_edgeTo LocalStar.WordPre.relabel_moves_generator
  LocalStar.WordPre.isAtom_iff LocalStar.WordPre.mapL_isParent LocalStar.AddrRec.symmetry_collision
  Word.pathSum LocalStar.PathInfo.pathSum_injective_iff LocalStar.PathInfo.pathSum_surjective
  LocalStar.AddrRec.pathSum_not_surjective_empty LocalStar.PathInfo.pathSum_fiber_iff
  LocalStar.PathInfo.pathSum_appL LocalStar.WordPre.pathSum_mapL
  LocalStar.WordPre.pathSum_universal LocalStar.WordPre.reconstruct_le
  LocalStar.AddrRec.pathSum_head_parent_injective LocalStar.WordPre.position_necessary
  LocalStar.AddrRec.rootPrefix_insufficient LocalStar.PathInfo.branch_collision
  LocalStar.WordPre.unary_eq_word LocalStar.PathInfo.unary_pathSum_bijective
  LocalStar.WordPre.pathSum_unary_id LocalStar.NumRep.add_eq_appL LocalStar.NumRep.succ_eq_gen
  LocalStar.NumRep.pathLE_iff_isDesc LocalStar.WordPre.treeN_def LocalStar.NumRep.mkZP
  LocalStar.NumRep.repZ TreeZ.mkZ LocalStar.NumRep.pair_collision LocalStar.NumRep.mkZP_surjective
  LocalStar.NumRep.mkZP_fiber LocalStar.NumPre.mkZP_eq_iff_rel LocalStar.NumRep.mkZP_add
  LocalStar.NumPre.repZ_add LocalStar.NumRep.repZ_mkZP TreeN.normal_unique
  LocalStar.NumRep.zQuot_left LocalStar.NumRep.zQuot_right TreeQ.mk TriplePath.toFrac
  LocalStar.NumPre.lens LocalStar.NumRep.triple_collision LocalStar.NumRep.mk_surjective
  LocalStar.NumRep.mk_fiber LocalStar.Prov.mk_eq_iff_rel LocalStar.NumRep.mk_eq_ofF_toFrac
  TreeQ.add_ofF LocalStar.Prov.forget_sectionQ LocalStar.Prov.sectionQ_not_leftInv
  LocalStar.Prov.prefixObs_injOn_depth_le LocalStar.Prov.branch_canon_strictly_refines
  LocalStar.NumPre.toFrac_chain LocalStar.NumRep.triple_denom_not_intrinsic
  LocalStar.Prov.sections_differ LocalStar.Prov.no_equivariant_section
  LocalStar.NumRep.triple_address_not_intrinsic LocalStar.Prov.canonQ_mk_eq_iff
  LocalStar.RatNF.canonQ LocalStar.RatNF.nf LocalStar.RatNF.canonQ_injective
  LocalStar.RatNF.nf_not_surjective LocalStar.RatNF.canonQ_image
  LocalStar.RatNF.unary_image_misses_zero LocalStar.RatNF.nf_add_compat
  LocalStar.RatNF.nf_mul_compat LocalStar.RatNF.canonQ_transfer LocalStar.RatNF.ofF_canonQ
  LocalStar.RatNF.nf_minimal LocalStar.RatNF.isNF_iff_coprime TreeR.ofQ TreeR.natR
  LocalStar.RayReal.ofQ_embedding TreeR.natR_injective TreeR.rat_dense TreeR.ofQ_add TreeR.ofQ_mul
  TreeR.ofQ_le_ofQ realArityIso LocalStar.RayReal.natR_factor LocalStar.RayReal.modulus_collision
  LocalStar.RayReal.seq_collision LocalStar.RayReal.prefixMap LocalStar.RayReal.rayOfPrefixes
  LocalStar.RayReal.prefixMap_injective LocalStar.RayReal.prefixMap_image
  LocalStar.RayPre.prefixAt_map Ray.depth_prefixAt LocalStar.RayReal.rayOfPrefixes_prefixAt
  LocalStar.RayReal.prefixAt_rayOfPrefixes LocalStar.RayReal.headOf_eq Ray.encode
  Ray.encode_not_injective Ray.encode_le_of_agree Ray.digit_l0 Ray.digit_l1 LocalStar.LinInfo.split
  ChildModule.projL ChildModule.projS LocalStar.LinInfo.split_injective ChildModule.projL_addV
  ChildModule.projS_addV LocalStar.LinPre.projL_perm LocalStar.LinPre.projS_perm
  ChildModule.dot_split LocalStar.LinInfo.split_leftInv LocalStar.LinInfo.projL_collision
  LocalStar.LinInfo.projS_collision LocalStar.LinPre.tv_not_perm_stable LocalStar.pairA
  LocalStar.dualInv LocalStar.transverse_duality_unique LocalStar.transverse_nondegenerate
  LocalStar.transverse_duality LocalStar.pairA_lin_left LocalStar.respDual_isLin
  LocalStar.dualInv_inT LocalStar.Zorn.flat_ne_coordDual LocalStar.RespInfo.respOf
  LocalStar.FTree.dtnMat LocalStar.FTree.freeResp LocalStar.RespInfo.subnetwork_collision
  LocalStar.RespInfo.respOf_eq_free LocalStar.RespPre.respOf_single_fiber
  LocalStar.FTree.dtnMat_symm LocalStar.FTree.dtnMat_row_sum LocalStar.FTree.dtn_psd
  LocalStar.FTree.dtn_kernel LocalStar.RespPre.pair_injOn_iff_alone
  LocalStar.RespInfo.vertices_not_from_response LocalStar.Ground.free_ne_grounded
  LocalStar.FTree.schurSeq LocalStar.FTree.ValidSchedule LocalStar.FTree.schur_eq_dtn
  LocalStar.FTree.schur_pivots_pos LocalStar.FTree.schur_order_independent
  LocalStar.FTree.effR_preserved LocalStar.FTree.energy_step_invariance
  LocalStar.FTree.glue_reduce_schur LocalStar.stepwise_eq_direct LocalStar.schur_comm_incompatible
  LocalStar.HistInfo.respMap LocalStar.HistInfo.ordResp
  LocalStar.HistInfo.history_not_from_response LocalStar.HistPre.ordResp_complete_const
  LocalStar.HistInfo.respMap_fiber LocalStar.response_iff_endpoint LocalStar.respR_determines
  LocalStar.HistInfo.complete_order_reconstruction LocalStar.HistInfo.center_collision
  LocalStar.HistInfo.omega_not_descend LocalStar.HistObs.final_numeric_const
  LocalStar.HistInfo.ordOmega LocalStar.omegaH LocalStar.HistPre.omega_alone_complete
  LocalStar.HistPre.final_omega_injective_nodup LocalStar.HistPre.revisit_collision
  LocalStar.HistObs.omega_injOn LocalStar.omega_skew LocalStar.omega_reverse
  LocalStar.sigmaR_relabel LocalStar.omega_ord_injective LocalStar.Zorn.histVol
  LocalStar.Zorn.histEven LocalStar.ZornPre.endpoint_orientation_last_insufficient
  LocalStar.Zorn.hist_orientation LocalStar.Zorn.hist_even_count LocalStar.Zorn.hist_odd_count
  LocalStar.ZornInfo.orientation_fibers LocalStar.Zorn.histVol_relabel
  LocalStar.Zorn.hist_swap_last LocalStar.Zorn.hist_reverse
  LocalStar.ZornPre.orientation_from_product LocalStar.ZornInfo.orientation_collision
  LocalStar.Zorn.static_response_no_orientation LocalStar.Zorn.prodH LocalStar.Zorn.prodH_eq_iff
  LocalStar.Zorn.prodH_iso LocalStar.Zorn.prodH_even LocalStar.Zorn.prodH_odd
  LocalStar.ZornPre.product_orientation_fibers LocalStar.Zorn.theta_iso
  LocalStar.Zorn.prodH_transport LocalStar.ZornPre.product_from_orientation
  LocalStar.ZornInfo.product_collision LocalStar.Zorn.no_full_S4_equivariance LocalStar.Zorn.schurZ
  LocalStar.ZornInfo.schur_collision LocalStar.Zorn.schurZ_idem LocalStar.ZornInfo.schurZ_fiber
  LocalStar.Zorn.schurZ_additive LocalStar.Zorn.schurZ_one LocalStar.Zorn.schurZ_not_multiplicative
  LocalStar.Zorn.schurZ_not_descends LocalStar.Zorn.descends_iff
  LocalStar.ZornInfo.schur_not_descends' LocalStar.Zorn.schurZ_LT LocalStar.Energy.embed
  LocalStar.Energy.embed_faithful LocalStar.Energy.density LocalStar.Energy.cpair_embed
  LocalStar.Energy.cdist2_embed LocalStar.Energy.cls_eq_iff LocalStar.Energy.comp_limit_unique Word
  LocalStar.WordAlg.wordMonoid LocalStar.WordAlg.nil_appL LocalStar.WordPre.unit_unique
  LocalStar.WordAlg.lift_single LocalStar.WordAlg.lift_unique LocalStar.WordAlg.appL_left_cancel
  LocalStar.WordAlg.appL_right_cancel LocalStar.WordAlg.lift_isHom LocalStar.WordAlg.appL_comm_iff
  LocalStar.WordAlg.unary_appL_comm LocalStar.WordAlg.empty_alphabet_word
  LocalStar.WordAlg.mapL_isHom LocalStar.WordAlg.mapL_injective LocalStar.WordPre.mapL_isAtom
  Word.root Word.Edge Word.IsDesc Word.child_injective Word.isDesc_refl
  LocalStar.WordAlg.isDesc_trans LocalStar.WordAlg.isDesc_antisymm LocalStar.WordAlg.isDesc_root
  Word.dpath_root_unique LocalStar.WordAlg.rootEdges_injective
  LocalStar.WordAlg.dpath_root_endpoint Word.no_cycle Word.connected Word.unitSum
  LocalStar.WordPre.pathSum_isHom LocalStar.WordPre.double_ne_pathSum
  LocalStar.WordPre.nonempty_not_hom LocalStar.AddrRec.pathSum_universal_empty
  LocalStar.PathInfo.unitSum_forgets_edges TreeN TreeN.zero TreeN.succ TreeN.add TreeN.mul
  LocalStar.NumRep.zero_eq_root LocalStar.NumRep.mul_cons TreeN.instCSR TreeN.add_assoc
  TreeN.add_comm TreeN.mul_comm TreeN.mul_assoc TreeN.left_distrib TreeN.succ_injective
  TreeN.succ_ne_zero TreeN.add_left_cancel TreeN.add_right_cancel TreeN.mul_left_cancel
  TreeN.le_antisymm TreeN.lt_or_eq_or_gt TreeN.decEq TreeZ LocalStar.NumRep.pairRel_equivalence
  TreeN.pairEq_trans TreeN.normPair_normal TreeN.normPair_pairEq LocalStar.NumRep.normPair_idem
  LocalStar.NumRep.repZ_injective TreeZ.instCRing TreeZ.mul_eq_zero TreeZ.mul_left_cancel
  TreeZ.le_total TreeZ.le_antisymm TreeZ.le_trans TreeZ.add_le_add_left TreeZ.ofN_injective
  TreeZ.ofN_add TreeZ.ofN_mul LocalStar.NumRep.ofN_embedding TriplePath TriplePath.Rel TreeQ Frac
  TriplePath.rel_iff_eqv TreeQ.mk_eq_mk_iff TriplePath.rel_refl TriplePath.rel_symm
  TriplePath.rel_trans TriplePath.denom_pos LocalStar.RatNF.canonQ_mk LocalStar.Alph.triple_empty
  LocalStar.Alph.treeQ_empty LocalStar.Alph.no_field_empty LocalStar.Alph.unary_inhabited
  LocalStar.Alph.unary_canon_ne_zero LocalStar.NumRep.unary_not_twoLetters
  LocalStar.Alph.realization_iff_two_letters TreeQ.instTField TreeQ.instTOField TreeQ.ofF
  TreeQ.zero_ne_one' TreeQ.charZero' LocalStar.Alph.addQ_letters_indep
  LocalStar.Alph.mulQ_letters_indep LocalStar.Alph.invQ_letters_indep
  LocalStar.Alph.ofF_letters_indep LocalStar.RatNF.nf_eqv LocalStar.RatNF.nf_idem
  LocalStar.RatNF.nf_unique LocalStar.RatNF.nf_eq_iff LocalStar.RatNF.isNF_unique
  LocalStar.RatNF.nf_neg_compat LocalStar.RatNF.add_not_closed LocalStar.Prov.forget_fiber
  LocalStar.Prov.forget_fiber_canon Ray Ray.prefixAt LocalStar.RayReal.Coherent Ray.Cyl
  Ray.prefixTopology LocalStar.RayPre.ray_def Ray.prefixAt_isParent
  LocalStar.RayReal.prefixAt_coherent Ray.isOpen_iff_cylinders Ray.cyl_open Ray.cyl_compl_open
  Ray.coherentLimit_agree Ray.eq_of_agree_all LocalStar.RayPre.unary_ray_unique
  Ray.boundary_disconnected Ray.cyl_not_compact TreeR TreeR.mkR TOField.CSeq
  TreeR.exists_regular_rep LocalStar.RayReal.mkR_fiber TreeR.mkR_eq_iff TreeR.instCRing
  TreeR.exists_inv_of_apart TreeR.le_antisymm TreeR.archimedean TreeR.lt_cotrans TreeR.limit_unique
  TreeR.tower_limit TreeR.extendR_unique TreeR.complete_of_lifting TreeR.complete_of_cauchyLifting
  LocalStar.RayReal.completeness_conditional Ray.coherentLimit RayUniform.modLimit_converges
  RayUniform.modLimit_agree RayUniform.rayLimit_unique RayUniform.modLimit_indep
  RayUniform.modLimit_eq_coherentLimit RayUniform.rayLimit_of_choice
  RayUniform.rayConverges_iff_open RayUniform.compact_iff_fan RayUniform.compact_iff_fan_child
  RayUniform.compact_b0 RayUniform.compact_b1 TreeR.rcauchy_iff_repDiag TreeR.repDiag_converges_iff
  TreeR.repComplete_of_ratModSel TreeR.modulusFree_of_lifting_ratSel TreeR.rawDiag_counterexample
  LocalStar.FTree.pairHull LocalStar.FTree.globalR LocalStar.FTree.GCauchy
  LocalStar.FTree.GCauchyMod LocalStar.FTree.GConverges LocalStar.FTree.GEquiv
  LocalStar.FTree.effR_independent LocalStar.FTree.bdR_independent
  LocalStar.FTree.effR_independent_total LocalStar.FTree.effR_self LocalStar.FTree.bdR_eq_effR
  LocalStar.FTree.bdR_lca LocalStar.FTree.globalR_eq_bdR LocalStar.FTree.globalR_eq_effR
  LocalStar.FTree.globalR_lca LocalStar.FTree.globalR_depth LocalStar.FTree.globalR_eq_path_length
  LocalStar.FTree.nodup_walk_same_edges LocalStar.FTree.lcaPath_sub
  LocalStar.FTree.pairHull_minimal LocalStar.FTree.globalR_schur LocalStar.FTree.globalR_nonneg
  LocalStar.FTree.globalR_self LocalStar.FTree.globalR_eq_zero_iff LocalStar.FTree.globalR_symm
  LocalStar.FTree.globalR_triangle LocalStar.FTree.globalR_ge_one LocalStar.FTree.ball_singleton
  LocalStar.FTree.globalR_not_ultrametric LocalStar.FTree.globalR_root_chain
  LocalStar.FTree.bdR_ultrametric LocalStar.FTree.gcauchy_iff_eventually_const
  LocalStar.FTree.gcauchy_eventually_const LocalStar.FTree.gcauchyMod_const
  LocalStar.FTree.gcauchy_converges LocalStar.FTree.gcauchyMod_converges
  LocalStar.FTree.gconverges_unique LocalStar.FTree.gconverges_iff_eventually_const
  LocalStar.FTree.gcauchy_equiv_const LocalStar.FTree.const_equiv_iff
  LocalStar.FTree.globalR_prefix_succ LocalStar.FTree.prefix_not_gcauchy
  LocalStar.FTree.prefix_not_converges LocalStar.VertexRay.vertex_vs_ray
  LocalStar.VertexRay.vertex_completion_trivial LocalStar.Energy.Comp LocalStar.Energy.MC
  LocalStar.Energy.HE LocalStar.Energy.Tower.converges LocalStar.Energy.complete_of_finPotChoice
  LocalStar.Energy.completeMod_iff_complete LocalStar.Energy.complete_iff_approx
  LocalStar.Energy.he_complete_of_locatedChoice LocalStar.SpaceAtlas.energy_scalar_transfer
  LocalStar.SpaceAtlas.energy_needs_scalar ChildModule.F ChildModule.addV ChildModule.smul
  ChildModule.dot FinSum.sumC ChildModule.addV_assoc ChildModule.addV_comm ChildModule.smul_addV
  ChildModule.mul_smul ChildModule.one_smul ChildModule.dot_comm ChildModule.dot_perm
  ChildModule.longitudinal_basis ChildModule.transverse_basis
  ChildModule.transverse_index_bijection ChildModule.tv_indep LocalStar.CPerm
  LocalStar.LinPre.natCast_ne_zero_iff ChildModule.InL ChildModule.InS
  ChildModule.projections_idempotent_complementary LocalStar.LinPre.decomposition_unique_all
  LocalStar.LinPre.inL_inS_zero_all LocalStar.LinPre.projS_inS_all ChildModule.range_projS
  ChildModule.inS_iff_projL_eq_zero LocalStar.LinPre.arity_zero_point LocalStar.IsLin
  LocalStar.Zorn.TD LocalStar.Zorn.evalD LocalStar.lin_repr LocalStar.coef_unique
  LocalStar.Zorn.TD_ext LocalStar.Zorn.polZ_nondegenerate LocalStar.Zorn.crossDD_unique
  LocalStar.FTree LocalStar.FTree.lapT LocalStar.FTree.energyT LocalStar.FTree.harm
  LocalStar.FTree.connected LocalStar.FTree.tree_no_cycle LocalStar.FTree.edge_unique_parent
  LocalStar.FTree.lapT_symm LocalStar.FTree.lapT_row_sum LocalStar.FTree.actT_const
  LocalStar.FTree.pair_self_eq_energy LocalStar.FTree.energyT_nonneg
  LocalStar.FTree.energyT_eq_zero_iff LocalStar.FTree.energyT_grounded_pos
  LocalStar.FTree.harm_spec LocalStar.FTree.harm_unique LocalStar.FTree.harm_energy_min
  LocalStar.FTree.harm_unique_iff LocalStar.FTree.harm_empty_not_unique
  LocalStar.FTree.lap_no_left_inverse LocalStar.FTree.dtn_grounded_pos LocalStar.FTree.dtn_energy
  LocalStar.FTree.dtnMat_sub_trace LocalStar.FTree.dtnMat_eq_freeResp LocalStar.FTree.dtnMat_glue
  LocalStar.Ground.grounded_unique LocalStar.Ground.Kgr_pos_def LocalStar.dtnMat_eq_iff
  LocalStar.reps_count LocalStar.reps_count_four LocalStar.census_nonzero_four
  LocalStar.census_zero_four LocalStar.UV LocalStar.K1 LocalStar.K0 LocalStar.FTree.twoStarTree
  LocalStar.K1_eq_add LocalStar.FTree.lapT_twoStar_eq_K1 LocalStar.FTree.K1_eq_add_via_assembly
  LocalStar.pivot_eq LocalStar.clique_conductance LocalStar.FTree.twoStar_pivot
  LocalStar.FTree.twoStar_clique LocalStar.C10_nonzero LocalStar.C20_nonzero
  LocalStar.C12_nonzero_iff LocalStar.growth_comm_one LocalStar.growth_comm_ge_two
  LocalStar.local_comm_transport LocalStar.tr_intertwine LocalStar.C12_transport_iff
  LocalStar.C10_not_transport LocalStar.C20_not_transport LocalStar.C10_compress_not_local
  LocalStar.FTree.lapT_glue LocalStar.FTree.energyT_glue LocalStar.LocalHistory
  LocalStar.LocalHistory.Admissible LocalStar.StrictNested LocalStar.IHist LocalStar.orders4
  LocalStar.GlobalHistory LocalStar.orders4_complete LocalStar.orders4_distinct
  LocalStar.orders4_count LocalStar.IHist.exhaust LocalStar.IHist.local_stabilizes
  LocalStar.omega_exchange LocalStar.final_telescope LocalStar.sched_reconstruct
  LocalStar.sched_dependent_not_swappable LocalStar.HistObs.weak_family_not_injOn
  LocalStar.comm_relabel LocalStar.locSig LocalStar.uOmega LocalStar.free_stabilization
  LocalStar.two_history_independence LocalStar.stabilized_observable_history_dependent
  LocalStar.static_vs_historical_exhaustive LocalStar.starHist_omega_differ
  LocalStar.starHist_same_final LocalStar.edge_disjoint_not_commuting
  LocalStar.histJ_interface_no_descent LocalStar.Zorn.Z4 LocalStar.Zorn.TT LocalStar.Zorn.vol
  LocalStar.Zorn.crossTT LocalStar.Zorn.zmul LocalStar.Zorn.oneZ LocalStar.Zorn.conjZ
  LocalStar.Zorn.normZ LocalStar.Zorn.zBasis_indep LocalStar.Zorn.zBasis_span
  LocalStar.Zorn.qstar_preconditions LocalStar.Zorn.vol_ne_zero LocalStar.Zorn.vol_change_basis
  LocalStar.Zorn.composition_algebra LocalStar.Zorn.normZ_mul LocalStar.Zorn.altZ_left
  LocalStar.Zorn.altZ_right LocalStar.Zorn.conjZ_anti LocalStar.Zorn.normZ_indefinite
  LocalStar.Zorn.zero_divisors LocalStar.Zorn.not_associative LocalStar.Zorn.zorn_identification
  LocalStar.Zorn.qJ_sq LocalStar.complex_T3 LocalStar.no_complex_T4 LocalStar.no_canonical_complex
  LocalStar.ZornPre.actZ_aut_iff LocalStar.Zorn.actZ_even_aut LocalStar.Zorn.actZ_odd_not_aut
  LocalStar.Zorn.derivZ_iff LocalStar.Zorn.ttT_derivation LocalStar.Zorn.blockZ_not_derivation
  LocalStar.Zorn.longitudinal_obstruction LocalStar.Zorn.schurZ_not_kerIdeal LocalStar.Zorn.zmulSZ
  LocalStar.ZornInfo.product_fibers LocalStar.Zorn.zmulSZ_composition_iff LocalStar.Zorn.actZ
  LocalStar.Zorn.thetaZ LocalStar.Zorn.theta_not_aut LocalStar.Zorn.theta_norm
  LocalStar.Zorn.interface_product_iff LocalStar.Zorn.interface_ambiguity
  LocalStar.Zorn.assoc_transport LocalStar.FTree.effR LocalStar.Green.Gb LocalStar.Green.Ginv
  LocalStar.Wired.Rinf LocalStar.Ground.Klim LocalStar.FTree.effR_measured LocalStar.FTree.effR_pos
  LocalStar.FTree.effR_eq_path_length LocalStar.FTree.bdR_eq_zero_iff LocalStar.Green.Gb_pos_def
  LocalStar.Green.Ginv_unique LocalStar.Wired.path_resistance_unbounded
  LocalStar.Wired.wiredR_converges LocalStar.Wired.wiredR_le_one LocalStar.Ground.Klim_converges
  LocalStar.Ground.Klim_pos_def LocalStar.Ground.Kcore_stability LocalStar.Energy.FinPot
  LocalStar.Energy.energy0 LocalStar.Energy.PosForm LocalStar.Energy.energy0_nonneg
  LocalStar.Energy.energy0_parallelogram LocalStar.Energy.energy0_pos_def
  LocalStar.Energy.energyForm_definite LocalStar.Energy.coercive_bounds LocalStar.Energy.cdist2_tri
  LocalStar.Energy.eq_of_cdist2_eq_zero LocalStar.Green.energy_converges
  LocalStar.Energy.formClosed_iff_l2 LocalStar.Energy.task06_closed LocalStar.Green.Green
  LocalStar.Green.Charge TreeR.extendR LocalStar.Green.Green_kirchhoff
  LocalStar.Green.poisson_not_unique LocalStar.Green.pairG_pos
  LocalStar.Green.completion_source_duality LocalStar.Green.weak_identity
  LocalStar.Green.klim_dual_injective LocalStar.Green.klim_dual_surjective LocalStar.FTree.gramG
  LocalStar.FTree.termGram LocalStar.FTree.dcoord LocalStar.K3 LocalStar.FTree.RefSchedule
  LocalStar.FTree.PairSchedule LocalStar.SComplex.SimplicialFace LocalStar.SComplex.BaryPt
  LocalStar.SComplex.realize LocalStar.SComplex.suppPlus LocalStar.SComplex.bdist
  LocalStar.SComplex.baryTopology LocalStar.SComplex.BaryPtE LocalStar.SComplex.weakTopology
  LocalStar.EdgeL1.l1dist LocalStar.isolated_star_simplex LocalStar.pivotElim_respP
  LocalStar.respP_pivot_ne_zero LocalStar.child_globalR LocalStar.child_gram
  LocalStar.child_gram_pos LocalStar.child_dcoord_indep LocalStar.Task20Tests.c4_tetrahedron_root
  LocalStar.Task20Tests.c4_tetrahedron_nonroot LocalStar.pivot_ne_zero LocalStar.energy_preserved
  LocalStar.nbr_addr_distinct LocalStar.nbr_globalR LocalStar.nbr_gram LocalStar.nbr_gram_pos
  LocalStar.nbr_dcoord_indep LocalStar.pext_harmonic LocalStar.pext_response
  LocalStar.K3_eq_isolated LocalStar.K2_block_ne_K3 LocalStar.Task20Tests.c8_four_simplex
  LocalStar.nbrTerminals LocalStar.mem_nbrTerminals LocalStar.nbrTerminals_nodup
  LocalStar.uembed_mem_nbrTerminals LocalStar.mid_not_terminal LocalStar.actT_twoStar
  LocalStar.twoStar_harm LocalStar.twoStar_dtn_nbr LocalStar.K3_eq_freeResp
  LocalStar.K3_eq_freeResp_all LocalStar.K3_mid_row LocalStar.twoStar_two_paths
  LocalStar.freeResp_nbr_address_indep LocalStar.freeResp_nbr_isolated
  LocalStar.freeResp_nbr_resistance LocalStar.freeResp_nbr_gram LocalStar.freeResp_nbr_affine_indep
  LocalStar.Task21Tests.t3_nonroot_eq LocalStar.Task21Tests.t11_K2_ne_freeResp
  LocalStar.chainL_nodup LocalStar.mem_chainL LocalStar.chainW_injective
  LocalStar.chain_dcoord_indep LocalStar.FTree.gramG_symm LocalStar.FTree.gramG_ref_left
  LocalStar.FTree.gramG_ref_right LocalStar.FTree.gramG_diag LocalStar.FTree.globalR_gram
  LocalStar.FTree.termGram_restrict LocalStar.FTree.gramG_pos_def
  LocalStar.FTree.affine_indep_general LocalStar.FTree.dcoord_lin_indep LocalStar.FTree.dcoord_span
  LocalStar.FTree.gramG_eq_gramRef LocalStar.FTree.gramRef_independent
  LocalStar.FTree.termGram_subtree_independent LocalStar.FTree.termGram_eq_gramRef
  LocalStar.FTree.gramG_eq_effR LocalStar.FTree.dtnMat_reduce_pair
  LocalStar.FTree.recover_resistance LocalStar.FTree.recover_resistance_tree
  LocalStar.FTree.recover_gram LocalStar.FTree.gram_schur_measured
  LocalStar.FTree.freeResp_refine_order LocalStar.Task20Tests.c12_same_response
  LocalStar.Task20Tests.c12_same_resistance LocalStar.FTree.dtnMat_refine
  LocalStar.FTree.freeResp_refine LocalStar.FTree.freeResp_overlap LocalStar.Task20Tests.c9_schur
  LocalStar.restriction_ne_schur LocalStar.Task20Tests.c9_not_restriction
  LocalStar.Task20Tests.c9_lambda3 LocalStar.FTree.termR_overlap LocalStar.FTree.termGram_overlap
  LocalStar.FTree.bdR_overlap LocalStar.FTree.gramRef_overlap LocalStar.FTree.gramG_change_ref
  LocalStar.FTree.gram_same_distances LocalStar.Task20Tests.c10_compat
  LocalStar.Task20Tests.c11_change LocalStar.FTree.ecoord LocalStar.FTree.gramG_coord
  LocalStar.FTree.globalR_coord_sum LocalStar.FTree.coord_overlap LocalStar.FTree.gramG_quad_eq
  LocalStar.FTree.simplex_gluing LocalStar.FTree.metric_does_not_fix_placement
  LocalStar.Task20Tests.n7_control LocalStar.SComplex.isFaceSet_iff_finite
  LocalStar.SComplex.subset_isFace LocalStar.SComplex.union_isFace LocalStar.SComplex.inter_isFace
  LocalStar.SComplex.faceIncl_antisymm LocalStar.SComplex.union_least
  LocalStar.SComplex.inter_greatest LocalStar.SComplex.nonempty_iff_terminals
  LocalStar.SComplex.toTerm_ofTerm LocalStar.SComplex.freeResp_enum_indep
  LocalStar.SComplex.faceResp_schur LocalStar.SComplex.face_recover_resistance
  LocalStar.SComplex.face_termR_restrict LocalStar.SComplex.face_change_ref
  LocalStar.SComplex.wsum_witness LocalStar.SComplex.total_eqv LocalStar.SComplex.realize_witness
  LocalStar.SComplex.realizePot LocalStar.SComplex.realize_vertex
  LocalStar.SComplex.realize_on_face LocalStar.SComplex.realize_injective
  LocalStar.SComplex.realization_inter LocalStar.SComplex.realization_empty
  LocalStar.SComplex.minFace_exists LocalStar.SComplex.minFace_unique
  LocalStar.SComplex.suppPlus_of_realize LocalStar.SComplex.relInt_suppPlus
  LocalStar.SComplex.relInt_disjoint LocalStar.SComplex.relInt_cover
  LocalStar.SComplex.face_affine_dim LocalStar.SComplex.face_dim_ref_indep
  LocalStar.SComplex.face_zero_cases LocalStar.SComplex.baryPt_zero
  LocalStar.SComplex.realization_zero LocalStar.SComplex.root_maximal_zero
  LocalStar.SComplex.chain_face_dim LocalStar.SComplex.no_dim_bound
  LocalStar.SComplex.extendFace_strict LocalStar.SComplex.no_maximal_face
  LocalStar.SComplex.incidence_not_recover LocalStar.SComplex.mapFace_incl_iff
  LocalStar.SComplex.bdist_eqv LocalStar.SComplex.bdist_symm LocalStar.SComplex.bdist_nonneg
  LocalStar.SComplex.bdist_triangle LocalStar.SComplex.bdist_eq_zero_iff
  LocalStar.SComplex.bdistE_eq_zero_iff LocalStar.SComplex.mk_eq_mk_iff
  LocalStar.EdgeL1.l1dist_eq_zero_iff LocalStar.SComplex.bdist_vertex
  LocalStar.EdgeL1.l1dist_of_ecoord LocalStar.SComplex.bary_ball_open
  LocalStar.SComplex.baryOpen_saturated LocalStar.SComplex.separate_of_not_eqv
  LocalStar.SComplex.realize_continuous LocalStar.SComplex.facePt_isometry
  LocalStar.SComplex.faceIncl_isometry LocalStar.SComplex.face_restrict_open
  LocalStar.SComplex.point_in_face LocalStar.SComplex.metric_open_weak_open
  LocalStar.SComplex.weak_strictly_finer LocalStar.SComplex.weightedU_weakOpen
  LocalStar.SComplex.weightedU_not_open LocalStar.SComplex.local_face_near_vertex
  LocalStar.SComplex.local_unbounded_dim_chain LocalStar.SComplex.bary_not_isolated
  LocalStar.SComplex.no_zero_dim_chart_bary LocalStar.GlobalOp.GEnd LocalStar.GlobalOp.pointPot
  LocalStar.GlobalOp.shiftWord LocalStar.GlobalOp.embStar LocalStar.GlobalOp.matExt
  LocalStar.GlobalOp.compress LocalStar.GlobalOp.lapOp LocalStar.GlobalOp.respG
  LocalStar.GlobalOp.GEnd.comp_assoc LocalStar.GlobalOp.GEnd.id_comp
  LocalStar.GlobalOp.GEnd.comp_id LocalStar.GlobalOp.GEnd.comp_add LocalStar.GlobalOp.GEnd.add_comp
  LocalStar.GlobalOp.GEnd.comp_smul LocalStar.GlobalOp.GEnd.smul_comp
  LocalStar.GlobalOp.GEnd.add_comm' LocalStar.GlobalOp.GEnd.add_assoc'
  LocalStar.GlobalOp.GEnd.add_neg' LocalStar.GlobalOp.GEnd.smul_add'
  LocalStar.GlobalOp.GEnd.add_smul' LocalStar.GlobalOp.GEnd.comp_congr
  LocalStar.GlobalOp.GEnd.app_matrix LocalStar.GlobalOp.GEnd.ext_point
  LocalStar.GlobalOp.pointPot_injective LocalStar.GlobalOp.expand_eqv
  LocalStar.GlobalOp.lincomb_indep LocalStar.GlobalOp.ray_family_indep
  LocalStar.GlobalOp.no_finite_carrier LocalStar.GlobalOp.id_not_finite_support
  LocalStar.GlobalOp.GEnd.arity_zero_scalar LocalStar.GlobalOp.word_action_faithful
  LocalStar.GlobalOp.shiftWord_point LocalStar.GlobalOp.shiftWord_appL
  LocalStar.GlobalOp.shiftWord_injective LocalStar.GlobalOp.shift_comm_iff
  LocalStar.GlobalOp.shiftGen_noncomm LocalStar.GlobalOp.arity_one_shift_comm
  LocalStar.GlobalOp.arity_zero_shift LocalStar.GlobalOp.shiftComb_indep
  LocalStar.GlobalOp.shiftComb_comp LocalStar.GlobalOp.embStar_mul LocalStar.GlobalOp.embStar_add
  LocalStar.GlobalOp.embStar_smul LocalStar.GlobalOp.embStar_injective
  LocalStar.GlobalOp.embStar_entry LocalStar.GlobalOp.embStar_one
  LocalStar.GlobalOp.embStar_one_not_id LocalStar.GlobalOp.arity_zero_embStar_one
  LocalStar.GlobalOp.emb_comm_zero_iff LocalStar.GlobalOp.matExt_mul LocalStar.GlobalOp.matExt_add
  LocalStar.GlobalOp.matExt_injective LocalStar.GlobalOp.matExt_enlarge
  LocalStar.GlobalOp.matExt_one LocalStar.GlobalOp.direct_system_mul
  LocalStar.GlobalOp.parent_child_comm_ne LocalStar.GlobalOp.sibling_comm_zero
  LocalStar.GlobalOp.infLap_vanish LocalStar.GlobalOp.lap_eq_actT
  LocalStar.GlobalOp.support_not_enough LocalStar.GlobalOp.pair0_lap
  LocalStar.GlobalOp.matExt_lapT_act LocalStar.GlobalOp.lapT_global_assembly
  LocalStar.GlobalOp.star_bridge LocalStar.GlobalOp.lapT_embStar_assembly
  LocalStar.GlobalOp.lap_not_finite_support LocalStar.GlobalOp.respG_fn
  LocalStar.GlobalOp.respG_entry LocalStar.GlobalOp.respG_reduce LocalStar.GlobalOp.respG_coherent
  LocalStar.GlobalOp.respG_overlap LocalStar.GlobalOp.compress_not_mul
  LocalStar.GlobalOp.compress_defect LocalStar.GlobalOp.compress_matExt
  LocalStar.GlobalOp.schur_not_global_additive LocalStar.GlobalOp.schur_ne_compress
  LocalStar.Coherence.schurStep_not_additive LocalStar.GlobalOp.GEnd.scalar_injective
  LocalStar.GlobalOp.generator_history_recovered LocalStar.GlobalOp.history_order_retained
  LocalStar.GlobalOp.product_forgets_segmentation
  LocalStar.GlobalOp.static_response_history_obstruction LocalStar.GlobalOp.zorn_no_faithful_global
  LocalStar.GlobalOp.zorn_no_faithful_global_literal LocalStar.GlobalOp.zorn_global_collision
  LocalStar.GlobalOp.proj_not_shift_comb LocalStar.GlobalOp.relab_shift LocalStar.GlobalOp.backWord
  LocalStar.GlobalOp.backGen LocalStar.GlobalOp.prefProj LocalStar.GlobalOp.rootProj
  LocalStar.GlobalOp.matUnit LocalStar.GlobalOp.PrimGen LocalStar.GlobalOp.lapGen
  LocalStar.GlobalOp.Central LocalStar.GlobalOp.swapOp LocalStar.GlobalOp.adU
  LocalStar.GlobalOp.pwb LocalStar.GlobalOp.collapse LocalStar.GlobalOp.backWord_appL
  LocalStar.GlobalOp.back_shift LocalStar.GlobalOp.back_shift_gen_ne
  LocalStar.GlobalOp.rootProj_eq_projS LocalStar.GlobalOp.matUnit_fn LocalStar.GlobalOp.matUnit_mul
  LocalStar.GlobalOp.matUnit_eq_matExt LocalStar.GlobalOp.matExt_units
  LocalStar.GlobalOp.primGen_matExt LocalStar.GlobalOp.primGen_projS
  LocalStar.GlobalOp.primGen_band LocalStar.GlobalOp.collapse_not_primGen
  LocalStar.GlobalOp.primGen_proper LocalStar.GlobalOp.primGen_arity_zero
  LocalStar.GlobalOp.lapOp_generated LocalStar.GlobalOp.primGen_lapOp
  LocalStar.GlobalOp.lapOp_arity_zero LocalStar.GlobalOp.rootProj_arity_zero
  LocalStar.GlobalOp.center_iff LocalStar.GlobalOp.center_scalar_unique
  LocalStar.GlobalOp.scalar_of_comm_matUnits LocalStar.GlobalOp.primGen_commutant_iff
  LocalStar.GlobalOp.primGen_center LocalStar.GlobalOp.shiftWord_root
  LocalStar.GlobalOp.matUnit_point_self LocalStar.GlobalOp.lap_diag_root_iff
  LocalStar.GlobalOp.root_not_canonical LocalStar.GlobalOp.adU_rootProj
  LocalStar.GlobalOp.adU_rootProj_ne LocalStar.GlobalOp.adU_shift_not_shift
  LocalStar.GlobalOp.adU_lap_ne LocalStar.GlobalOp.adU_matUnit LocalStar.GlobalOp.pwb_mul_ext
  LocalStar.GlobalOp.pwb_mul_ret LocalStar.GlobalOp.pwb_mul_incomp LocalStar.GlobalOp.matUnit_pwb
  LocalStar.PrefixPartial LocalStar.PrefixPartial.mulP LocalStar.PrefixPartial.one
  LocalStar.PrefixPartial.invP LocalStar.PrefixPartial.act LocalStar.PrefixPartial.polyEval
  LocalStar.PrefixPartial.MaxProperIdem LocalStar.PrefixPartial.evalSym LocalStar.GlobalOp.rho
  LocalStar.GlobalOp.spanOp LocalStar.GlobalOp.InPrefixSpan LocalStar.GlobalOp.levelSum
  LocalStar.PrefixPartial.mulP_ext LocalStar.PrefixPartial.mulP_ret
  LocalStar.PrefixPartial.mulP_incomp LocalStar.PrefixPartial.zero_mulP
  LocalStar.PrefixPartial.mulP_zero LocalStar.PrefixPartial.one_mulP
  LocalStar.PrefixPartial.mulP_one LocalStar.PrefixPartial.one_ne_zero
  LocalStar.PrefixPartial.pair_ne_zero LocalStar.PrefixPartial.act_mul
  LocalStar.PrefixPartial.act_faithful LocalStar.PrefixPartial.mulP_assoc
  LocalStar.PrefixPartial.invP_invP LocalStar.PrefixPartial.invP_mulP
  LocalStar.PrefixPartial.mulP_inv_mulP LocalStar.PrefixPartial.inv_mulP_inv
  LocalStar.PrefixPartial.idem_iff LocalStar.PrefixPartial.idem_comm
  LocalStar.PrefixPartial.inverse_unique LocalStar.PrefixPartial.group_unit_iff
  LocalStar.PrefixPartial.inverse_monoid_with_zero LocalStar.GlobalOp.rho_zero
  LocalStar.GlobalOp.rho_one LocalStar.GlobalOp.rho_mul LocalStar.GlobalOp.rho_faithful
  LocalStar.GlobalOp.rho_point LocalStar.GlobalOp.rho_invP_ent LocalStar.GlobalOp.spre_eq_stripPre
  LocalStar.GlobalOp.span_add LocalStar.GlobalOp.span_smul LocalStar.GlobalOp.span_comp
  LocalStar.GlobalOp.prodTerms_spec LocalStar.GlobalOp.span_congr
  LocalStar.GlobalOp.primGen_iff_span LocalStar.GlobalOp.matUnit_in_span
  LocalStar.GlobalOp.matExt_in_span LocalStar.GlobalOp.lapOp_in_span
  LocalStar.GlobalOp.lapGen_in_span LocalStar.GlobalOp.rootDefect_in_span
  LocalStar.GlobalOp.span_proper LocalStar.GlobalOp.span_arity_zero
  LocalStar.PrefixPartial.evalSym_appL LocalStar.PrefixPartial.evalSym_onto
  LocalStar.PrefixPartial.evalSym_not_injective LocalStar.PrefixPartial.unary_evalSym_ne_zero
  LocalStar.PrefixPartial.polyEval_isHom LocalStar.PrefixPartial.polyEval_gens
  LocalStar.PrefixPartial.polyEval_unique LocalStar.PrefixPartial.polyEval_self
  LocalStar.PrefixPartial.maxProperIdem_iff LocalStar.PrefixPartial.pair_single_injective
  LocalStar.PrefixPartial.maxProperIdem_orth LocalStar.PrefixPartial.below_unique_max
  LocalStar.PrefixPartial.iso_preserves_max LocalStar.PrefixPartial.iso_first_level
  LocalStar.PrefixPartial.arity_zero_no_max LocalStar.PrefixPartial.child_inj_le
  LocalStar.PrefixPartial.child_bij_eq LocalStar.PrefixPartial.childMap_symm_left
  LocalStar.PrefixPartial.arity_invariant LocalStar.GlobalOp.rootDefect_eq
  LocalStar.GlobalOp.rootDefect_ne_zero LocalStar.GlobalOp.levelSum_ne_id
  LocalStar.GlobalOp.rootDefect_arity_zero LocalStar.PrefixPartial.arity_zero_carrier
  LocalStar.PrefixPartial.arity_zero_comm LocalStar.PrefixPartial.arity_zero_invP
  LocalStar.PrefixPartial.unary_comparable LocalStar.PrefixPartial.unary_mul_ne_zero
  LocalStar.PrefixPartial.unary_fwd_comm LocalStar.PrefixPartial.fwd_bwd_noncomm
  LocalStar.PrefixPartial.distinct_children_zero_product LocalStar.PrefixPartial.EStar
  LocalStar.PrefixPartial.ILE LocalStar.PrefixPartial.ICovers LocalStar.PrefixPartial.CoverPath
  LocalStar.PrefixPartial.IDepth LocalStar.PrefixPartial.IsLCUB LocalStar.PrefixWord.reverseWord
  LocalStar.PrefixWord.lcp LocalStar.PrefixPartial.FullDomain LocalStar.PrefixPartial.FDStar
  LocalStar.PrefixPartial.IsIrred LocalStar.PrefixPartial.ParentFD
  LocalStar.PrefixPartial.rangeIdem LocalStar.PrefixPartial.PIso LocalStar.PrefixPartial.childMap
  LocalStar.PrefixPartial.mapPP LocalStar.RootedRel.Anc LocalStar.RootedRel.RDist
  LocalStar.PrefixPartial.EParent LocalStar.PrefixPartial.ile_refl
  LocalStar.PrefixPartial.ile_antisymm LocalStar.PrefixPartial.ile_trans
  LocalStar.PrefixPartial.ile_one LocalStar.PrefixPartial.greatest_unique
  LocalStar.PrefixPartial.nzIdem_unique_word LocalStar.PrefixPartial.eWord_wordE
  LocalStar.PrefixPartial.wordE_eWord LocalStar.PrefixPartial.ile_pair_iff
  LocalStar.PrefixPartial.PIso.ile_iff LocalStar.PrefixPartial.PIso.fwd_nzIdem_iff
  LocalStar.PrefixPartial.covers_pair_iff LocalStar.PrefixPartial.exists_pred
  LocalStar.PrefixPartial.pred_unique LocalStar.PrefixPartial.one_no_pred
  LocalStar.PrefixPartial.PIso.covers_iff LocalStar.PrefixPartial.coverPath_exists
  LocalStar.PrefixPartial.coverPath_unique LocalStar.PrefixPartial.coverPath_depth
  LocalStar.PrefixPartial.iDepth_pair_iff LocalStar.PrefixPartial.iDepth_one_iff
  LocalStar.PrefixPartial.iDepth_covers LocalStar.PrefixPartial.ne_of_iDepth_ne
  LocalStar.PrefixPartial.PIso.iDepth_iff LocalStar.PrefixPartial.orientation_test
  LocalStar.PrefixPartial.orientation_unary LocalStar.PrefixPartial.orientation_arity_zero
  LocalStar.PrefixWord.reverse_reverse LocalStar.PrefixWord.depth_reverse
  LocalStar.PrefixWord.reverse_appL LocalStar.PrefixWord.reverse_not_hom
  LocalStar.PrefixWord.prefParent_iff_isParent_reverse
  LocalStar.PrefixWord.prefDesc_iff_isDesc_reverse LocalStar.PrefixPartial.eToGrowth_edges
  LocalStar.PrefixPartial.eToGrowth_ancestry LocalStar.PrefixPartial.eToGrowth_depth
  LocalStar.PrefixPartial.recon_vertex_bij LocalStar.PrefixPartial.recon_root
  LocalStar.PrefixPartial.recon_edges LocalStar.PrefixPartial.recon_depth
  LocalStar.PrefixPartial.recon_ancestry LocalStar.PrefixPartial.recon_branching
  LocalStar.PrefixPartial.isLCUB_lcp LocalStar.PrefixPartial.isLCUB_exists_unique
  LocalStar.PrefixPartial.PIso.isLCUB_iff LocalStar.PrefixPartial.mul_ne_zero_iff_comparable
  LocalStar.PrefixPartial.incomparable_mul_zero LocalStar.PrefixWord.prefDesc_lcp_iff
  LocalStar.PrefixPartial.fullDomain_iff LocalStar.PrefixPartial.fullDomain_mul
  LocalStar.PrefixPartial.not_fullDomain_zero LocalStar.PrefixPartial.fullDomain_unique_word
  LocalStar.PrefixPartial.wordFD_appL LocalStar.PrefixPartial.fdWord_mul
  LocalStar.PrefixPartial.irred_single LocalStar.PrefixPartial.irred_form
  LocalStar.PrefixPartial.irred_single_injective LocalStar.PrefixPartial.fd_factor
  LocalStar.PrefixPartial.fd_factor_unique LocalStar.PrefixPartial.PIso.fullDomain_iff
  LocalStar.PrefixPartial.PIso.irred_iff LocalStar.PrefixPartial.fdIso_irred
  LocalStar.PrefixPartial.parentFD_pair_iff LocalStar.PrefixPartial.one_no_parentFD
  LocalStar.PrefixPartial.exists_parentFD LocalStar.PrefixPartial.parentFD_unique
  LocalStar.PrefixPartial.root_unique LocalStar.PrefixPartial.distinct_children
  LocalStar.PrefixPartial.anc_one_iff LocalStar.PrefixPartial.reachable_from_one
  LocalStar.PrefixPartial.no_cycle LocalStar.PrefixPartial.isAnc_parentFD_iff
  LocalStar.PrefixPartial.fdTree_iso LocalStar.PrefixPartial.fdTree_anc
  LocalStar.PrefixPartial.rangeE_bij LocalStar.PrefixPartial.literal_index_not_edge
  LocalStar.PrefixPartial.literal_index_unary LocalStar.PrefixPartial.fdToE_edges
  LocalStar.PrefixPartial.fd_branching LocalStar.PrefixPartial.first_level_both
  LocalStar.PrefixPartial.rangeIdem_irred_max LocalStar.PrefixPartial.rangeIdem_injective
  LocalStar.PrefixPartial.rangeIdem_surjective LocalStar.PrefixPartial.PIso.rangeIdem
  LocalStar.PrefixPartial.PIso.fwd_zero LocalStar.PrefixPartial.PIso.fwd_one
  LocalStar.PrefixPartial.PIso.fwd_invP LocalStar.PrefixPartial.PIso.bwd_mul
  LocalStar.PrefixPartial.childMap_spec LocalStar.PrefixPartial.childMap_symm_right
  LocalStar.PrefixPartial.childMap_injective LocalStar.PrefixPartial.childMap_surjective
  LocalStar.PrefixPartial.mapPP_zero LocalStar.PrefixPartial.mapPP_one
  LocalStar.PrefixPartial.mapPP_mul LocalStar.PrefixPartial.mapPP_invP
  LocalStar.PrefixPartial.permIso LocalStar.PrefixPartial.permIso_childMap
  LocalStar.PrefixPartial.perm_moves_label LocalStar.PrefixPartial.iso_eq_mapPP
  LocalStar.PrefixPartial.iso_determined LocalStar.PrefixPartial.automorphism_classification
  LocalStar.RootedRel.rdist_transport LocalStar.PrefixPartial.rdist_isParent_iff
  LocalStar.PrefixPartial.rdist_globalR LocalStar.PrefixPartial.rdist_exists_unique
  LocalStar.PrefixPartial.rdist_zero_iff LocalStar.PrefixPartial.rdist_symm
  LocalStar.PrefixPartial.rdist_triangle LocalStar.PrefixPartial.rdist_parent
  LocalStar.PrefixPartial.rdist_path_length LocalStar.PrefixPartial.rdist_fd_globalR
  LocalStar.PrefixPartial.rdist_e_globalR LocalStar.PrefixPartial.e_literal_mismatch
  LocalStar.PrefixPartial.fd_path_resistance LocalStar.PrefixPartial.globalR_iso_invariant
  LocalStar.PrefixPartial.edgeFD_parent LocalStar.PrefixPartial.parentFD_edge
  LocalStar.PrefixPartial.edgeFD_child_injective LocalStar.PrefixPartial.edgeFD_injective
  LocalStar.PrefixPartial.edgeFD_generator LocalStar.PrefixPartial.rootEdges_FD
  LocalStar.PrefixPartial.fwd_history_recorded LocalStar.PrefixPartial.fwdHist_injective
  LocalStar.PrefixPartial.mixed_history_lost LocalStar.PrefixPartial.history_leaves_fd
  LocalStar.PrefixPartial.semilattice_extra_automorphism LocalStar.PrefixPartial.twist_order_iff
  LocalStar.PrefixPartial.units_trivial LocalStar.PrefixPartial.npo_pair_iff
  LocalStar.PrefixPartial.domain_range_recovery LocalStar.PrefixPartial.no_algebraic_selection
  LocalStar.RawPrefixTerm LocalStar.RawPrefixTerm.PresentedStep
  LocalStar.RawPrefixTerm.PresentedRel LocalStar.presSetoid LocalStar.PresentedPrefix
  LocalStar.PresentedPrefix.mulQ LocalStar.PresentedPrefix.invQ
  LocalStar.PresentedPrefix.evalPresented LocalStar.PresentedPrefix.ofPP
  LocalStar.PresentedPrefix.presIso LocalStar.PresentedPrefix.FDQ LocalStar.PresentedPrefix.lenQ
  LocalStar.PresentedPrefix.fwdCount LocalStar.PresentedPrefix.bwdCount
  LocalStar.RawPrefixTerm.presentedRel_congr LocalStar.RawPrefixTerm.presentedRel_least
  LocalStar.PresentedPrefix.mk_eq_iff LocalStar.PresentedPrefix.mulQ_assoc
  LocalStar.PresentedPrefix.oneQ_mulQ LocalStar.PresentedPrefix.mulQ_oneQ
  LocalStar.PresentedPrefix.zeroQ_mulQ LocalStar.PresentedPrefix.mulQ_zeroQ
  LocalStar.PresentedPrefix.bwdQ_fwdQ LocalStar.PresentedPrefix.bwdQ_fwdQ_ne
  LocalStar.PresentedPrefix.monoid_with_zero LocalStar.PresentedPrefix.evalRaw_step
  LocalStar.PresentedPrefix.evalRaw_sound LocalStar.PresentedPrefix.completeness
  LocalStar.PresentedPrefix.rel_iff_eval LocalStar.PresentedPrefix.kernel_trivial
  LocalStar.PresentedPrefix.ofPP_evalRaw LocalStar.PresentedPrefix.presMonoid
  LocalStar.PresentedPrefix.presGens LocalStar.PresentedPrefix.PresIso
  LocalStar.PresentedPrefix.presIso_laws LocalStar.PresentedPrefix.ofPP_evalPresented
  LocalStar.PresentedPrefix.evalPresented_ofPP LocalStar.PresentedPrefix.evalPresented_injective
  LocalStar.PresentedPrefix.evalPresented_surjective LocalStar.PresentedPrefix.evalPresented_invQ
  LocalStar.PresentedPrefix.ofPP_mul LocalStar.PresentedPrefix.ofPP_invP
  LocalStar.PresentedPrefix.canonTerm LocalStar.PresentedPrefix.normal_form_exists
  LocalStar.PresentedPrefix.normal_form_cases LocalStar.PresentedPrefix.nfQ_injective
  LocalStar.PresentedPrefix.zeroQ_ne_nfQ LocalStar.PresentedPrefix.eq_iff_canon
  LocalStar.PresentedPrefix.nfQ_mul LocalStar.PresentedPrefix.decPP
  LocalStar.PresentedPrefix.decPresentedRel LocalStar.PresentedPrefix.decEqPresented
  LocalStar.PresentedPrefix.word_problem LocalStar.PresentedPrefix.presLift
  LocalStar.PresentedPrefix.presLift_hom LocalStar.PresentedPrefix.presLift_unique
  LocalStar.PresentedPrefix.presLift_eq_polyEval LocalStar.PresentedPrefix.oneQ_ne_zeroQ
  LocalStar.PresentedPrefix.raw_cases_zero LocalStar.PresentedPrefix.arity_zero_two_elements
  LocalStar.PresentedPrefix.unary_mulQ_ne_zero LocalStar.PresentedPrefix.unary_fwd_comm
  LocalStar.PresentedPrefix.fwd_bwd_asymmetry LocalStar.PresentedPrefix.distinct_generators
  LocalStar.PresentedPrefix.FullDomainQ LocalStar.PresentedPrefix.fullDomainQ_iff
  LocalStar.PresentedPrefix.wordQ LocalStar.PresentedPrefix.qWord
  LocalStar.PresentedPrefix.qWord_mulFDQ LocalStar.PresentedPrefix.fwdWordQ_appL
  LocalStar.PresentedPrefix.IsIrredQ LocalStar.PresentedPrefix.isIrredQ_iff
  LocalStar.PresentedPrefix.ParentQ LocalStar.PresentedPrefix.presTree_iso
  LocalStar.PresentedPrefix.presTree_agrees LocalStar.PresentedPrefix.root_characterization
  LocalStar.PresentedPrefix.presTree_anc LocalStar.PresentedPrefix.presTree_depth
  LocalStar.PresentedPrefix.presTree_no_cycle LocalStar.PresentedPrefix.presTree_edges
  LocalStar.PresentedPrefix.presented_branching LocalStar.PresentedPrefix.isIdemQ_iff
  LocalStar.PresentedPrefix.idemQ_le_iff LocalStar.PresentedPrefix.maxProperIdemQ_iff
  LocalStar.PresentedPrefix.branching_reconstruction LocalStar.PresentedPrefix.PresAlgIso
  LocalStar.PresentedPrefix.presented_arity_invariant LocalStar.PresentedPrefix.presPermIso
  LocalStar.PresentedPrefix.presented_automorphism_classification
  LocalStar.PresentedPrefix.iso_moves_generators LocalStar.PresentedPrefix.lenQ_intrinsic
  LocalStar.PresentedPrefix.lenQ_one LocalStar.PresentedPrefix.lenQ_irred
  LocalStar.PresentedPrefix.lenQ_mul LocalStar.PresentedPrefix.lenQ_unique
  LocalStar.PresentedPrefix.lenQ_iso LocalStar.PresentedPrefix.lenQ_wordQ
  LocalStar.PresentedPrefix.lenQ_attained LocalStar.PresentedPrefix.arity_zero_fd
  LocalStar.PresentedPrefix.unary_length_iso LocalStar.PresentedPrefix.rdistQ_globalR
  LocalStar.PresentedPrefix.rdistQ_globalR_vertices LocalStar.PresentedPrefix.rdistQ_exists_unique
  LocalStar.PresentedPrefix.presQ_edge_resistance LocalStar.PresentedPrefix.lenQ_globalR
  LocalStar.PresentedPrefix.globalR_presIso_invariant LocalStar.PresentedPrefix.balance_invariant
  LocalStar.RawPrefixTerm.bwd_fwd_ne_one LocalStar.RawPrefixTerm.bracketing_distinct
  LocalStar.PresentedPrefix.history_collapse LocalStar.PresentedPrefix.bracketing_collapse
  LocalStar.PresentedPrefix.evalRaw_histTerm LocalStar.PresentedPrefix.cancellation_balance
  LocalStar.PresentedPrefix.cancellation_unique LocalStar.PresentedPrefix.profile_not_invariant
  LocalStar.PresentedPrefix.zero_class_unbalanced LocalStar.RawTermOn
  LocalStar.RawTermOn.PresentedStepOn LocalStar.RawTermOn.PresentedRelOn LocalStar.presSetoidOn
  LocalStar.PresentedOn LocalStar.PresentedOn.mulOn LocalStar.PresentedOn.liftOn
  LocalStar.PresentedOn.relOn LocalStar.PresentedOn.normalizeOn LocalStar.PresentedOn.FDOn
  LocalStar.PresentedOn.ParentOn LocalStar.PresentedOn.AlgIsoOn LocalStar.PresentedOn.AlphaEquiv
  LocalStar.PresentedOn.genMap LocalStar.GenericComparison.genToPres
  LocalStar.UnaryUniversal.treeNLift LocalStar.UnaryUniversal.zLift
  LocalStar.RawTermOn.presentedRelOn_least LocalStar.PresentedOn.mulOn_assoc
  LocalStar.PresentedOn.bwdOn_fwdOn LocalStar.PresentedOn.bwdOn_fwdOn_ne
  LocalStar.PresentedOn.zeroOn_ne_oneOn LocalStar.PresentedOn.liftOn_unique
  LocalStar.PresentedOn.nfOn_injective LocalStar.PresentedOn.nf_exists_iff_dec
  LocalStar.PresentedOn.completeness_of_dec LocalStar.PresentedOn.normalizeOn_correct
  LocalStar.PresentedOn.word_problem_on LocalStar.PresentedOn.fd_word_iso
  LocalStar.PresentedOn.irred_iff LocalStar.PresentedOn.fd_tree_iso
  LocalStar.PresentedOn.iso_classification LocalStar.PresentedOn.automorphism_classification
  LocalStar.GenericComparison.comparison_iso LocalStar.GenericComparison.liftOn_compat
  LocalStar.UnaryUniversal.unary_free_monoid LocalStar.UnaryPresented.fd_unary_iso
  LocalStar.UnaryUniversal.treeZ_group_completion LocalStar.SComplex.BaryCSeq
  LocalStar.SComplex.BaryCEquiv LocalStar.SComplex.BaryComplete LocalStar.SComplex.embedBary
  LocalStar.SComplex.completedDist LocalStar.SComplex.infSeq LocalStar.SComplex.infPoint
  LocalStar.SComplex.BaryPtR LocalStar.SComplex.coordC LocalStar.SComplex.completionTopology
  LocalStar.SComplex.weakTopologyE LocalStar.SComplex.bdistE_triangle
  LocalStar.SComplex.baryPtE_zero_unique LocalStar.SComplex.baryCEquiv_refl
  LocalStar.SComplex.baryCEquiv_symm LocalStar.SComplex.baryCEquiv_trans
  LocalStar.SComplex.baryCEquiv_of_seq_eq LocalStar.SComplex.constB_equiv_iff
  LocalStar.SComplex.completedDist_symm LocalStar.SComplex.completedDist_nonneg
  LocalStar.SComplex.completedDist_triangle LocalStar.SComplex.completedDist_eq_zero_iff
  LocalStar.SComplex.completedDist_embed LocalStar.SComplex.completedDist_vertex
  LocalStar.SComplex.embedBary_injective LocalStar.SComplex.embed_dense
  LocalStar.SComplex.dist_embed_seq_le LocalStar.SComplex.embed_not_surjective_of_pos
  LocalStar.SComplex.complete_zero LocalStar.SComplex.embed_surjective_classification
  LocalStar.SComplex.toReal LocalStar.SComplex.toReal_eqv_iff LocalStar.SComplex.toReal_mix_coef
  LocalStar.SComplex.realizeR_toReal LocalStar.SComplex.toReal_coord_compat
  LocalStar.SComplex.realDist_toReal LocalStar.SComplex.coordC_nonneg
  LocalStar.SComplex.coordC_le_one LocalStar.SComplex.coordC_root
  LocalStar.SComplex.coordC_child_le LocalStar.SComplex.coordC_le_add
  LocalStar.SComplex.coordC_infPoint_lower LocalStar.SComplex.infPoint_no_finite_real
  LocalStar.SComplex.infPoint_infinite_support LocalStar.SComplex.cball_open
  LocalStar.SComplex.embed_continuous LocalStar.SComplex.induced_open_iff
  LocalStar.SComplex.embed_dense_open LocalStar.SComplex.separate_of_apart
  LocalStar.SComplex.not_nbhd_indist LocalStar.SComplex.separate_embed
  LocalStar.SComplex.face_embed_isometry LocalStar.SComplex.weakE_strictly_finer
  LocalStar.SComplex.completion_trace_ne_weak LocalStar.SComplex.ball_not_totallyBounded
  LocalStar.SComplex.rayPt_separated LocalStar.SComplex.cball_not_totallyBounded
  LocalStar.SComplex.rayC_separated LocalStar.SComplex.not_locallyCompact_root
  LocalStar.SComplex.not_locallyCompact_completion_root LocalStar.SComplex.compact_totallyBoundedE
  LocalStar.SComplex.compact_totallyBoundedC LocalStar.SComplex.completion_local_dim
  LocalStar.SComplex.no_chart_at_root_completion LocalStar.SComplex.no_chart_at_root_rational
  LocalStar.SComplex.locallyCompact_of_chart LocalStar.SComplex.BaryTower.tower_converges
  LocalStar.SComplex.tower_converges' LocalStar.SComplex.cconverges_unique
  LocalStar.SComplex.tower_limit_unique LocalStar.SComplex.complete_of_lifting
  LocalStar.interleave_static LocalStar.SpaceAtlas.boundary_atlas
  LocalStar.SpaceAtlas.omega_not_locally_compact LocalStar.Coherence.reduce_coherent
  LocalStar.Coherence.overlap_diagram LocalStar.Coherence.schurStep_homogeneous
  LocalStar.Origin.zorn_no_faithful_assoc LocalStar.Origin.schurZ_no_induced_product
  LocalStar.Origin.static_source_no_omega LocalStar.Origin.common_source_finer
  LocalStar.Origin.opMul_assoc LocalStar.Origin.zorn_no_faithful_op_rep
  LocalStar.Coherence.reduce_coherent_sched LocalStar.SComplex.bdist_mix
  LocalStar.SComplex.realize_mix TreeR.intervalsConnected_iff_origin TreeR.isOpen_iff_intervals
  TreeR.translate_open Child TwoLetters ChildOmega QStar LocalStar.Prov.ProvQ TreeR.SequenceLifting
  ChildModule.tv LocalStar.LV LocalStar.FTree.BNonempty LocalStar.Energy.energyForm
  LocalStar.Energy.FinPotChoice RayUniform.modLimit LocalStar.Energy.energy0_eq_energyT
  LocalStar.SComplex.BaryPtE.mk
