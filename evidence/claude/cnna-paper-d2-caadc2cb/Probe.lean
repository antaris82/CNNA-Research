import LocalStar.TreeSchur
import Phase3_0001.Reduction
import Phase3_0058.AmbientShift
import Phase3_0059.AmbientShiftLaws
import Phase3_0059.ShiftDefect
import Phase3_0060.DefectTransport
import Phase3_0060.OmegaDefectBridge
import Phase3_0082.SectorFlowCharacterization
import Phase3_0092.WaveCore
import Phase3_0093.DynamicSchur
import Phase3_0093.WaveClosedDifference
import Phase3_0095.ShellWaveTransport
import Phase3_0095.WaveChartBridge
import Phase3_0095.WaveTransportGap
import Phase3_0096.TransportDefect
import Phase3_0096.WaveFiniteBudget
import Phase3_0097.CoreIteration
import Phase3_0098.CoreProductForm
import Phase3_0098.ResolutionInformation
import Phase3_0098.WaveVariation
import Phase3_0099.ActionContinuant
import Phase3_0099.CoreCompletion
import Phase3_0100.CompletedGroup
import Phase3_0102.AngleContinuant
import Phase3_0102.FixedArityDynamics
import Phase3_0103.BinaryBlockReadout
import Phase3_0103.MonitoredEffects
import Phase3_0105.Memory
import Phase3_0105.ShiftLapse
import Phase3_0117.WordBudget
import Phase3_0118.RegionalAccess
import Phase3_0118.RegionalAutonomy
import Phase3_0135.BranchingBalance
import Phase3_0135.BranchingDegree
import Phase3_0135.EdgeBranching
import Phase3_0136.BranchingAdjoint
import Phase3_0136.BranchingWord
import Phase3_0137.BranchingResolution
import Phase3_0137.CompletedBranching
import Phase3_0140.GlobalHolding
import Phase3_0141.HoldingInvariance
import Phase3_0145.HoldingApply
import Phase3_0148.DirectedAperture
import Phase3_0159.GenesisEntryObstruction
import Phase3_0160.GenesisRegionalReduction
import Phase3_0174.GenesisHaarNonRelaxation
import Phase3_0198.GenesisDRPPhaseMeasure
import Phase3_0198.GenesisFoilAutonomy
import Phase3_0199.GenesisFoilFutureQuotient
import Phase3_0204.FoilO6BilateralEnergyObstruction
import Phase3_0204.FoilO6EnergyGaps
import Phase3_0207.CylinderImplicitOrder
import Phase3_0212.C109Clock
import Phase3_0212.CL104Outlet
import Phase3_0212.CL104TwoTick
import Phase3_0212.CL107Actual
import Phase3_0212.CL107Window
import Phase3_0212.CL112Channel
import Phase3_0212.CL112Hull
import Phase3_0212.CL114Filter
import Phase3_0212.CL114Ritz
import Phase3_0212.CL30NativeFactorization
import Phase3_0212.CR19b74OutletNonfinite
import Phase3_0212.CompletedBranchingRelations
import Phase3_0212.HoldingShell
import Phase3_0217.CL215ProjectiveDynamics
import Phase3_0218.CL216CompletionDynamics
import Phase3_0219.CL217EqualEnergy
import Phase3_0219.CL217ExactStride
import Phase3_0219.CL217ReadHistory
import Phase3_0219.CL217RegionalRigidity
import Phase3_0220.CL218StarCompression
import Phase3_0221.CL219AdmittedStarClassification
import Phase3_0221.CL219StarSampling
import Phase3_0221.CL219StarStride
import Phase3_0244.CL205GCount
import Phase3_0244.CL205GO6Core
import Phase3_0250.CL160ArmVacuum
import Phase3_0250.CL160NativeClosedReturn
import Phase3_0250.CL160NativeO6SeamResponse
import Phase3_0250.CL160NativeOutletLimit
import Phase3_0250.CL160NativeSamplingMoment
import Phase3_0253.CR5901637bStrongProduct
import Phase3_0261.CL288JointStep
import Phase3_0261.CL288NativeBinaryPhaseCounter
import Phase3_0263.FixedCarrierChordScale
import Phase3_0263.FixedCarrierClock
import Phase3_0263.FixedCarrierClockLimit
import Phase3_0263.FixedChordLimit
import Phase3_0263.FixedChordWeak
import Phase3_0263.NativePhaseLimit
import Phase3_0264.ArrivalTiming
import Phase3_0264.ContactSelection
import Phase3_0264.ContactTreeN
import Phase3_0264.LoadedContact
import Phase3_0264.OmegaCellTreeN
import Phase3_0264.RadiativeContact
import Phase3_0264.SixArm
import Phase3_0264.TagDependence
import Phase3_0266.CommonExecution
import Phase3_0266.EnergySwap
import Phase3_0266.IntrinsicExecution
import Phase3_0266.Res17Hamilton
import Phase3_0268.CellGlobalOrbit
import Phase3_0269.HeldBudget
import Phase3_0269.HeldRefinement
import Phase3_0269.HeldTurns
import Phase3_0269.SixArmBridge
import Phase3_0269.SixArmStoredSynthesis
import Phase3_0269.SixArmWordLedger
import Phase3_0269.StreamSynthesis
import RESEARCH_R235_RESPONSE_NONPERIODIC.R235_ResponseNonperiodic
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_PeriodArithmetic
import Rootless_Global.G0j24ExteriorEnergyVisibility
import Rootless_Global.G449FiniteHaarEnergyOperator
import Rootless_Global.G453HaarResolvent
import Rootless_Global.G460HaarGraphClosedness
import Rootless_Global.G461HaarFormOperatorRepresentation
import Rootless_Global.G462HaarProjectedOperatorBudget
import Rootless_Global.G465StrictHaarOperatorDomain
import Rootless_Global.G597HaarBoundaryHierarchicalKernel
import Rootless_Global.G609HaarHalfPlaneCrossGram
import Rootless_Global.G685HaarGeneratedResponseAlgebra
import Rootless_Global.G690HaarSpectralCounting
import Rootless_Global.G698HaarCriticalCounting
import Rootless_Global.G721HaarImplicitDynamics
#print axioms CNNA.ArrivalTiming.positive_at
#print axioms CNNA.ArrivalTiming.zero_other_site
#print axioms CNNA.ArrivalTiming.zero_other_time
#print axioms CNNA.CellGlobalOrbit.autonomous_exists
#print axioms CNNA.CellGlobalOrbit.input_error
#print axioms CNNA.CellGlobalOrbit.path_propagation
#print axioms CNNA.CellGlobalOrbit.run_window
#print axioms CNNA.ClosedReturn.returned_energy
#print axioms CNNA.ClosedReturn.round_reads
#print axioms CNNA.ClosedReturn.scaled_return_energy
#print axioms CNNA.ClosedReturn.unit_dark_then_return
#print axioms CNNA.ContactSelection.different_grid
#print axioms CNNA.ContactTreeN.trigger
#print axioms CNNA.HeldBudget.released_bank
#print axioms CNNA.HeldBudget.sum_cost
#print axioms CNNA.HeldBudget.total_prepared
#print axioms CNNA.HeldRefinement.actual_cost_split
#print axioms CNNA.HeldRefinement.actual_total_cap
#print axioms CNNA.HeldRefinement.chord_identity
#print axioms CNNA.HeldRefinement.instant_throughput
#print axioms CNNA.HeldRefinement.release_energy
#print axioms CNNA.HeldTurns.bank_reaches
#print axioms CNNA.HeldTurns.input_reaches
#print axioms CNNA.IntrinsicContact.Common
#print axioms CNNA.IntrinsicContact.both_orders_inequivalent
#print axioms CNNA.IntrinsicContact.both_orders_inverse
#print axioms CNNA.IntrinsicContact.both_orders_same_energy
#print axioms CNNA.IntrinsicContact.common_iff
#print axioms CNNA.IntrinsicContact.common_pair_limit_impossible
#print axioms CNNA.JointStep.collision
#print axioms CNNA.JointStep.collision_total
#print axioms CNNA.JointStep.minus
#print axioms CNNA.JointStep.one_tick_balance
#print axioms CNNA.JointStep.plus
#print axioms CNNA.JointStep.split
#print axioms CNNA.LoadedContact.control
#print axioms CNNA.LoadedContact.energy
#print axioms CNNA.LoadedContact.reversible
#print axioms CNNA.NativePhaseLimit.phase_exists
#print axioms CNNA.NativePhaseLimit.phase_square_le
#print axioms CNNA.NativePhaseLimit.phase_unique
#print axioms CNNA.OmegaCellTreeN.channels
#print axioms CNNA.OmegaCellTreeN.cone
#print axioms CNNA.OmegaCellTreeN.evolve
#print axioms CNNA.OmegaCellTreeN.no_clock
#print axioms CNNA.PaperFNativeBinary.binary_first
#print axioms CNNA.PaperFNativeBinary.binary_second
#print axioms CNNA.PaperFNativeBinary.phase_power
#print axioms CNNA.PaperFNativeSampling.native_outlet_amplitude_pos
#print axioms CNNA.PaperFNativeSampling.native_outlet_emission_factor
#print axioms CNNA.PaperFNativeSampling.native_scaled_emission_exact
#print axioms CNNA.PaperFNativeSampling.native_scaled_emission_limit
#print axioms CNNA.PaperFNativeSampling.outlet_mass_prefix
#print axioms CNNA.PaperFO6Seam.first_bank
#print axioms CNNA.PaperFO6Seam.pair_energy
#print axioms CNNA.PaperFO6Seam.pair_level
#print axioms CNNA.PaperFO6Seam.phase_visible_after_two
#print axioms CNNA.PaperFO6Seam.seam_sign_contrast
#print axioms CNNA.PaperFO6Seam.second_bank
#print axioms CNNA.PaperFOutletLimit.critical_window_lower
#print axioms CNNA.PaperFOutletLimit.diagonal_tail_limit
#print axioms CNNA.PaperFOutletLimit.iterated_mass_limits_differ
#print axioms CNNA.PaperFOutletLimit.short_window_mass_limit
#print axioms CNNA.Radiative.contact
#print axioms CNNA.Radiative.energy
#print axioms CNNA.Radiative.quiet
#print axioms CNNA.Radiative.reversible
#print axioms CNNA.Radiative.step
#print axioms CNNA.RadiativeEnergy.donor_to_reserve
#print axioms CNNA.RadiativeEnergy.equal_donor_weight
#print axioms CNNA.RadiativeEnergy.graph_not_conserved
#print axioms CNNA.RadiativeEnergy.graph_weights
#print axioms CNNA.RadiativeEnergy.mode_energy
#print axioms CNNA.RadiativeEnergy.reserve_to_donor
#print axioms CNNA.RadiativeEnergy.reversed_exchange
#print axioms CNNA.RadiativeEnergy.window_incompatible
#print axioms CNNA.ReserveHamilton.graph
#print axioms CNNA.ReserveHamilton.meter_fixed
#print axioms CNNA.SixArm.frame
#print axioms CNNA.SixArm.read_path
#print axioms CNNA.SixArm.read_step
#print axioms CNNA.SixArm.reversible
#print axioms CNNA.SixArm.six
#print axioms CNNA.SixArmStoredSynthesis.finite_joint
#print axioms CNNA.SixArmStoredSynthesis.history_split
#print axioms CNNA.SixArmStoredSynthesis.two_streams
#print axioms CNNA.SixArmStoredSynthesis.two_streams_modulus
#print axioms CNNA.SixArmWordLedger.arbitrary_balance
#print axioms CNNA.SixArmWordLedger.arbitrary_snapshot
#print axioms CNNA.SixArmWordLedger.path_unpath
#print axioms CNNA.SixArmWordLedger.unpath_path
#print axioms CNNA.SixArmWordLedger.word_pair
#print axioms CNNA.StreamSynthesis.Admissible
#print axioms CNNA.StrongProduct.not_finite
#print axioms CNNA.StrongProduct.outlet_stages
#print axioms CNNA.StrongProduct.paired_stages
#print axioms CNNA.StrongProduct.power_converges
#print axioms CNNA.TagDependence.ControlWindow
#print axioms CNNA.TagDependence.inputProduct
#print axioms CNNA.TagDependence.left_exact_domain
#print axioms CNNA.TagDependence.no_trigger_at
#print axioms CNNA.TagDependence.right_exact_domain
#print axioms LocalStar.FTree.dtn_schur_step
#print axioms LocalStar.FTree.energy_step_invariance
#print axioms LocalStar.FTree.schur_pivots_pos
#print axioms LocalStar.Rootless.AdmittedStarClassification.positive_canonical_read_iff
#print axioms LocalStar.Rootless.AdmittedStarClassification.positive_stride_classification
#print axioms LocalStar.Rootless.CL30.selected_no_exchange
#print axioms LocalStar.Rootless.CL30.selected_reverse_unit_gap
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.defect_energy
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.p3ct_transport_wave_scaled_defect
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.phaseAcross
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport_cayley_eq_iff
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport_coordinates
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport_embedded_wave_defect_energy
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport_embedded_wave_iff
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport_intertwines_step
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport_pair
#print axioms LocalStar.Rootless.CNNAWaveTransportContext.transport_step_eq_iff
#print axioms LocalStar.Rootless.CompletionDynamics.compatible_iff_extension
#print axioms LocalStar.Rootless.CompletionDynamics.regional_extension_iff
#print axioms LocalStar.Rootless.CompletionDynamics.run_uniform_error
#print axioms LocalStar.Rootless.EqualEnergy.no_energy_predictor
#print axioms LocalStar.Rootless.ExactStride.all_positive_strides
#print axioms LocalStar.Rootless.FixedCarrierChordScale.chord_squared
#print axioms LocalStar.Rootless.FixedCarrierClock.energy
#print axioms LocalStar.Rootless.FixedCarrierClock.proj
#print axioms LocalStar.Rootless.FixedCarrierClock.visible
#print axioms LocalStar.Rootless.FixedCarrierClockLimit.fixed_carrier_weak_limit
#print axioms LocalStar.Rootless.FixedCarrierClockLimit.no_composition
#print axioms LocalStar.Rootless.FixedChordLimit.delta
#print axioms LocalStar.Rootless.FixedChordWeak.chord_scaled_weak_limit
#print axioms LocalStar.Rootless.PaperG.arm_adjoint
#print axioms LocalStar.Rootless.PaperG.arm_ccr
#print axioms LocalStar.Rootless.PaperG.arm_no_energy_bound
#print axioms LocalStar.Rootless.PaperG.arm_vacuum_iff
#print axioms LocalStar.Rootless.PaperG.count_range_project
#print axioms LocalStar.Rootless.PaperG.lower_mode
#print axioms LocalStar.Rootless.PaperG.lower_vacuum
#print axioms LocalStar.Rootless.PaperG.number_factor_iff
#print axioms LocalStar.Rootless.PaperG.number_mode
#print axioms LocalStar.Rootless.PaperG.number_no_single_response
#print axioms LocalStar.Rootless.PaperG.number_nonneg
#print axioms LocalStar.Rootless.PaperG.raise_mode
#print axioms LocalStar.Rootless.PaperG.read_injective
#print axioms LocalStar.Rootless.ProjectiveDynamics.common_tick
#print axioms LocalStar.Rootless.ProjectiveDynamics.existence_iff
#print axioms LocalStar.Rootless.ProjectiveDynamics.factors
#print axioms LocalStar.Rootless.ProjectiveDynamics.necessary
#print axioms LocalStar.Rootless.ProjectiveDynamics.unique
#print axioms LocalStar.Rootless.ReadHistory.agree_forever
#print axioms LocalStar.Rootless.ReadHistory.read_after
#print axioms LocalStar.Rootless.RegionalRigidity.common_sign
#print axioms LocalStar.Rootless.RegionalRigidity.divisible_trivial
#print axioms LocalStar.Rootless.RegionalRigidity.read_recurrence
#print axioms LocalStar.Rootless.StarCompression.compression
#print axioms LocalStar.Rootless.StarCompression.gain
#print axioms LocalStar.Rootless.StarCompression.gain_bound
#print axioms LocalStar.Rootless.StarCompression.star
#print axioms LocalStar.Rootless.StarCompression.star_idem
#print axioms LocalStar.Rootless.StarCompression.star_pair
#print axioms LocalStar.Rootless.StarCompression.turn
#print axioms LocalStar.Rootless.StarSampling.arity_affine
#print axioms LocalStar.Rootless.StarSampling.classification
#print axioms LocalStar.Rootless.StarStride.obstruction
#print axioms LocalStar.Rootless.StarStride.recurrence
#print axioms LocalStar.Rootless.c107_actual_word
#print axioms LocalStar.Rootless.c107_parity_cancels
#print axioms LocalStar.Rootless.c107_window_determinant
#print axioms LocalStar.Rootless.c107_window_factor
#print axioms LocalStar.Rootless.c109_lam_t
#print axioms LocalStar.Rootless.c114_not_additive
#print axioms LocalStar.Rootless.c114_rate_strict_drop
#print axioms LocalStar.Rootless.c114_ritz_chart
#print axioms LocalStar.Rootless.c114_ritz_unit
#print axioms LocalStar.Rootless.c114_unit_tangent_norm
#print axioms LocalStar.Rootless.c114_wave_ritz_binding
#print axioms LocalStar.Rootless.cl104Out
#print axioms LocalStar.Rootless.cl104_a_closed
#print axioms LocalStar.Rootless.cl104_beta_sq_pos
#print axioms LocalStar.Rootless.cl104_beta_sq_rational
#print axioms LocalStar.Rootless.cl104_c_lambda
#print axioms LocalStar.Rootless.cl104_cut_orbit_u
#print axioms LocalStar.Rootless.cl104_final_read_contrast
#print axioms LocalStar.Rootless.cl104_incoming_counterexample
#print axioms LocalStar.Rootless.cl104_inlet_counterexample
#print axioms LocalStar.Rootless.cl104_inv_step
#print axioms LocalStar.Rootless.cl104_no_return
#print axioms LocalStar.Rootless.cl104_orbit_u
#print axioms LocalStar.Rootless.cl104_outlet_exists
#print axioms LocalStar.Rootless.cl104_outlet_not_cut_expr
#print axioms LocalStar.Rootless.cl104_projected_powers
#print axioms LocalStar.Rootless.cl104_reconstruction
#print axioms LocalStar.Rootless.cl104_remainder_decay
#print axioms LocalStar.Rootless.cl104_remainder_energy
#print axioms LocalStar.Rootless.cl104_return_witness
#print axioms LocalStar.Rootless.cl104_step_inv
#print axioms LocalStar.Rootless.cl104_step_pair
#print axioms LocalStar.Rootless.cl104_step_u
#print axioms LocalStar.Rootless.cl104_step_v0
#print axioms LocalStar.Rootless.cl104_step_vs
#print axioms LocalStar.Rootless.cl104_step_w0
#print axioms LocalStar.Rootless.cl104_step_ws
#print axioms LocalStar.Rootless.cl104_tail_energy
#print axioms LocalStar.Rootless.cl22AllowedHistory
#print axioms LocalStar.Rootless.cl22_back_child
#print axioms LocalStar.Rootless.cl22_finite_labels_strict
#print axioms LocalStar.Rootless.cl22_history_resolution
#print axioms LocalStar.Rootless.cl24_full_toeplitz
#print axioms LocalStar.Rootless.cl24_omitted_range
#print axioms LocalStar.Rootless.cl24_projected_kirchhoff
#print axioms LocalStar.Rootless.cl24_selected_cuntz
#print axioms LocalStar.Rootless.cl24_transport_child
#print axioms LocalStar.Rootless.cl35_implicit_nonnegative
#print axioms LocalStar.Rootless.cl35_implicit_preserves_constants
#print axioms LocalStar.Rootless.cnnaADM_rate_succ
#print axioms LocalStar.Rootless.cnnaActionContinuantPair
#print axioms LocalStar.Rootless.cnnaBinary_resonance
#print axioms LocalStar.Rootless.cnnaBinary_zero_path_not_minimum
#print axioms LocalStar.Rootless.cnnaMemory_exact_eliminate
#print axioms LocalStar.Rootless.cnnaMemory_reflection_return_budget
#print axioms LocalStar.Rootless.cnnaMemory_return_budget
#print axioms LocalStar.Rootless.cnnaMemory_sector_return
#print axioms LocalStar.Rootless.cnnaMemory_variable_return_budget
#print axioms LocalStar.Rootless.cnnaMode_endpoint_coefficient
#print axioms LocalStar.Rootless.cnnaMode_position_recurrence
#print axioms LocalStar.Rootless.cnnaWaveA
#print axioms LocalStar.Rootless.cnnaWaveB
#print axioms LocalStar.Rootless.cnnaWaveCayley_unit
#print axioms LocalStar.Rootless.cnnaWaveGenerator_skew
#print axioms LocalStar.Rootless.cnnaWaveGenerator_square
#print axioms LocalStar.Rootless.cnnaWaveMode
#print axioms LocalStar.Rootless.cnnaWaveMode_energy
#print axioms LocalStar.Rootless.cnnaWaveMode_in_chart
#print axioms LocalStar.Rootless.cnnaWaveMode_symplectic
#print axioms LocalStar.Rootless.ffRegionalAdvance
#print axioms LocalStar.Rootless.ffRegionalFutureSetoid
#print axioms LocalStar.Rootless.ffRegionalRead
#print axioms LocalStar.Rootless.ff_arc_common_frequency_dot_fixed
#print axioms LocalStar.Rootless.ff_arc_native_harmonic_prefix
#print axioms LocalStar.Rootless.ff_arc_native_port_orbit
#print axioms LocalStar.Rootless.ff_arc_nonresonant
#print axioms LocalStar.Rootless.ff_entry_unit_registered_weights
#print axioms LocalStar.Rootless.ff_foil_autonomy_section_iff
#print axioms LocalStar.Rootless.ff_foil_autonomy_unique
#print axioms LocalStar.Rootless.ff_foil_future_fibre_invariant
#print axioms LocalStar.Rootless.ff_foil_future_refinement
#print axioms LocalStar.Rootless.ff_haar_gap_pos
#print axioms LocalStar.Rootless.ff_haar_no_common_resolved_limit
#print axioms LocalStar.Rootless.ff_haar_resolved_nonrelaxation
#print axioms LocalStar.Rootless.ff_o6_inlet_drift_no_lower_bound
#print axioms LocalStar.Rootless.ff_o6_taper_energy_level
#print axioms LocalStar.Rootless.ff_o6_taper_gap_formula
#print axioms LocalStar.Rootless.ff_o6_taper_two_edges_opposite_gaps
#print axioms LocalStar.Rootless.ff_o6_vac_arm_step
#print axioms LocalStar.Rootless.ff_o6_vac_finite_form_gap
#print axioms LocalStar.Rootless.ff_o6_vac_fixed_mode_error
#print axioms LocalStar.Rootless.ff_o6_vac_fixed_mode_limit
#print axioms LocalStar.Rootless.ff_o6_vac_window_balance
#print axioms LocalStar.Rootless.ff_regional_advance_read
#print axioms LocalStar.Rootless.ff_regional_current_not_future
#print axioms LocalStar.Rootless.ff_regional_future_coarsest
#print axioms LocalStar.Rootless.ff_regional_future_step
#print axioms LocalStar.Rootless.ff_regional_no_normalized_weight_update
#print axioms LocalStar.Rootless.ff_regional_no_snapshot_update
#print axioms LocalStar.Rootless.ff_regional_snapshot_error_attained
#print axioms LocalStar.Rootless.ff_regional_snapshot_error_lower
#print axioms LocalStar.Rootless.ff_regional_snapshot_error_lower_normalized
#print axioms LocalStar.Rootless.ff_regional_snapshot_gap
#print axioms LocalStar.Rootless.ff_regional_snapshot_optimal
#print axioms LocalStar.Rootless.ff_regional_swapped_unit_energy
#print axioms LocalStar.Rootless.ff_regional_swapped_unit_same_view
#print axioms LocalStar.Rootless.ff_regional_swapped_unit_weights
#print axioms LocalStar.Rootless.gf112_channel_mul
#print axioms LocalStar.Rootless.gf112_cut_channel_instrument
#print axioms LocalStar.Rootless.gf112_cut_channel_signs
#print axioms LocalStar.Rootless.gf112_hull_product
#print axioms LocalStar.Rootless.gf112_trace_fixed
#print axioms LocalStar.Rootless.omegaBinaryHaarFormWitness_domain
#print axioms LocalStar.Rootless.omegaBinaryHaarFormWitness_not_operator
#print axioms LocalStar.Rootless.omegaBinaryHaarOperatorDomain_strict
#print axioms LocalStar.Rootless.omegaBinaryHaarSeriesOperator_norm
#print axioms LocalStar.Rootless.omegaFiniteFreeResponse_exterior_cost_zero
#print axioms LocalStar.Rootless.omegaFiniteFreeResponse_exterior_gap
#print axioms LocalStar.Rootless.omegaFiniteFreeResponse_exterior_zero
#print axioms LocalStar.Rootless.omegaHaarDepthRate_word
#print axioms LocalStar.Rootless.omegaHaarFormEquation_unique
#print axioms LocalStar.Rootless.omegaHaarTrackedGraph_closed_relative
#print axioms LocalStar.Rootless.omegaHaarTrackedGraph_domain_dense
#print axioms LocalStar.Rootless.omegaHaarTrackedGraph_iff_form_pair
#print axioms LocalStar.Rootless.omegaHaarTrackedGraph_uniform_cut_budget
#print axioms LocalStar.Rootless.omegaHaarTrackedResolvent_form_equation
#print axioms LocalStar.Rootless.omegaHaarUnboundedCut_excludes_graph
#print axioms LocalStar.Rootless.omegaHaarWordRate
#print axioms LocalStar.Rootless.p3_iter_adjoint
#print axioms LocalStar.Rootless.p3_observation_defect
#print axioms LocalStar.Rootless.p3_observation_memory
#print axioms LocalStar.Rootless.p3_observation_no_loss_iff
#print axioms LocalStar.Rootless.p3_path_strict_loss
#print axioms LocalStar.Rootless.p3_projection_energy_split
#print axioms LocalStar.Rootless.p3_sector_compression
#print axioms LocalStar.Rootless.p3_sector_mode_defect
#print axioms LocalStar.Rootless.p3acc_boundary_word_commute
#print axioms LocalStar.Rootless.p3bh_ambient_back_shift
#print axioms LocalStar.Rootless.p3bh_ambient_shift_fix_complement
#print axioms LocalStar.Rootless.p3bh_ambient_shift_not_surjective
#print axioms LocalStar.Rootless.p3bh_ambient_shift_pair
#print axioms LocalStar.Rootless.p3bh_lift_pair
#print axioms LocalStar.Rootless.p3bh_lift_residual
#print axioms LocalStar.Rootless.p3bi_ambient_adjoint
#print axioms LocalStar.Rootless.p3bi_ambient_defect_orthogonal
#print axioms LocalStar.Rootless.p3bi_back_kernel_iff
#print axioms LocalStar.Rootless.p3bi_defect_coordinates
#print axioms LocalStar.Rootless.p3bi_image_iff
#print axioms LocalStar.Rootless.p3bjDefect
#print axioms LocalStar.Rootless.p3bj_adjoint_image_idem
#print axioms LocalStar.Rootless.p3bj_defect_comp
#print axioms LocalStar.Rootless.p3bj_defect_orthogonal
#print axioms LocalStar.Rootless.p3bj_defect_transport
#print axioms LocalStar.Rootless.p3bj_defect_twist_covariance
#print axioms LocalStar.Rootless.p3bj_marking_holonomy_realized_zero
#print axioms LocalStar.Rootless.p3bj_omega_shift_defect
#print axioms LocalStar.Rootless.p3bj_omega_shift_defect_orthogonal_twice
#print axioms LocalStar.Rootless.p3bj_omega_shift_defect_twice
#print axioms LocalStar.Rootless.p3bj_rotated_shift_defect
#print axioms LocalStar.Rootless.p3ca_W_inv
#print axioms LocalStar.Rootless.p3ca_W_pair
#print axioms LocalStar.Rootless.p3ca_step_adj
#print axioms LocalStar.Rootless.p3ca_step_back
#print axioms LocalStar.Rootless.p3cf_reminimize_kirchhoff
#print axioms LocalStar.Rootless.p3cont_primitive_memory_bridge
#print axioms LocalStar.Rootless.p3cq_wave_doubling_factor
#print axioms LocalStar.Rootless.p3cs_cayley_gap_closed
#print axioms LocalStar.Rootless.p3ct_finite_wave_budget
#print axioms LocalStar.Rootless.p3cu_core_iterate_constant
#print axioms LocalStar.Rootless.p3cu_core_iterate_energy
#print axioms LocalStar.Rootless.p3cu_core_iterate_point_energy
#print axioms LocalStar.Rootless.p3cu_core_iterate_read
#print axioms LocalStar.Rootless.p3cvWaveAction
#print axioms LocalStar.Rootless.p3cv_core_depth_energy_invariant
#print axioms LocalStar.Rootless.p3cv_core_depth_share_invariant
#print axioms LocalStar.Rootless.p3cv_core_depth_share_nonneg
#print axioms LocalStar.Rootless.p3cv_core_depth_share_sum
#print axioms LocalStar.Rootless.p3cv_core_observation_factors
#print axioms LocalStar.Rootless.p3cv_core_product_energy_lower
#print axioms LocalStar.Rootless.p3cv_core_product_energy_upper
#print axioms LocalStar.Rootless.p3cv_wave_action_boundary
#print axioms LocalStar.Rootless.p3cv_wave_action_expansion
#print axioms LocalStar.Rootless.p3cv_wave_action_left
#print axioms LocalStar.Rootless.p3cv_wave_action_right
#print axioms LocalStar.Rootless.p3cv_wave_two_step_stationary
#print axioms LocalStar.Rootless.p3cw_core_completed_read
#print axioms LocalStar.Rootless.p3cw_core_mc_resp
#print axioms LocalStar.Rootless.p3cx_completed_add
#print axioms LocalStar.Rootless.p3cx_completed_inverse_step
#print axioms LocalStar.Rootless.p3cx_completed_zero
#print axioms LocalStar.Rootless.p3cx_wave_inverse
#print axioms LocalStar.Rootless.p3cz_arity_expr_commute
#print axioms LocalStar.Rootless.p3cz_arity_history_fixed_range
#print axioms LocalStar.Rootless.p3cz_arity_history_preserves_sector
#print axioms LocalStar.Rootless.p3cz_binary_region_algebra_commute
#print axioms LocalStar.Rootless.p3cz_rational_angle_leakage
#print axioms LocalStar.Rootless.p3cz_rotation_imag_continuant
#print axioms LocalStar.Rootless.p3cz_rotation_imag_recurrence
#print axioms LocalStar.Rootless.p3cz_same_arity_commute
#print axioms LocalStar.Rootless.p3da_binary_block_line
#print axioms LocalStar.Rootless.p3da_binary_mode_orth
#print axioms LocalStar.Rootless.p3da_binary_mode_unit
#print axioms LocalStar.Rootless.p3da_binary_modes_total
#print axioms LocalStar.Rootless.p3da_effect_complete
#print axioms LocalStar.Rootless.p3da_gram_partition
#print axioms LocalStar.Rootless.p3da_monitor_complete
#print axioms LocalStar.Rootless.p3dap_aperture_step
#print axioms LocalStar.Rootless.p3dap_backward_complement
#print axioms LocalStar.Rootless.p3dap_not_backward_invariant
#print axioms LocalStar.Rootless.p3dap_pr_forward_backward_asymmetry
#print axioms LocalStar.Rootless.p3dap_proj_idem
#print axioms LocalStar.Rootless.p3dap_proj_symm
#print axioms LocalStar.Rootless.p3dap_project_step_absorbs
#print axioms LocalStar.Rootless.p3dp_all_boundaries_word_scalar
#print axioms LocalStar.Rootless.p3dp_boundary_coherence_equal
#print axioms LocalStar.Rootless.p3dp_boundary_future_now_iff
#print axioms LocalStar.Rootless.p3emHost_child_degree
#print axioms LocalStar.Rootless.p3emHost_translate_child
#print axioms LocalStar.Rootless.p3emHost_translate_degree
#print axioms LocalStar.Rootless.p3em_child_cross_pair
#print axioms LocalStar.Rootless.p3em_child_edge_range
#print axioms LocalStar.Rootless.p3em_child_pair
#print axioms LocalStar.Rootless.p3em_child_parent
#print axioms LocalStar.Rootless.p3em_parent_child
#print axioms LocalStar.Rootless.p3en_child_sum_pair
#print axioms LocalStar.Rootless.p3en_projected_branch_balance
#print axioms LocalStar.Rootless.p3eo_finite_adjoint
#print axioms LocalStar.Rootless.p3eo_finite_cross
#print axioms LocalStar.Rootless.p3eo_normal_first_ne_side
#print axioms LocalStar.Rootless.p3eo_normal_first_unique
#print axioms LocalStar.Rootless.p3eo_normal_seed_ne_side
#print axioms LocalStar.Rootless.p3eo_normal_seed_unique
#print axioms LocalStar.Rootless.p3eo_normal_side_unique
#print axioms LocalStar.Rootless.p3ep_finite_back_coord
#print axioms LocalStar.Rootless.p3ep_omitted_label_resolution
#print axioms LocalStar.Rootless.p3ep_selected_label_resolution
#print axioms LocalStar.Rootless.p3es_spine_holding
#print axioms LocalStar.Rootless.p3et_downstream_cut_invariant
#print axioms LocalStar.Rootless.p3et_downstream_mode_step
#print axioms LocalStar.Rootless.p3et_holding_cut_invariant
#print axioms LocalStar.Rootless.p3et_spine_incoming
#print axioms LocalStar.Rootless.p58_full_shell_rank_one
#print axioms LocalStar.Rootless.p58_invariant_downstream
#print axioms LocalStar.Rootless.p58_shell_autonomous_orbit
#print axioms LocalStar.Rootless.p58_shell_bank_balance
#print axioms LocalStar.Rootless.p58_shell_invariant_outer
#print axioms LocalStar.Rootless.p58_shell_no_return
#print axioms LocalStar.Rootless.p58_shell_retained_energy_ratio
#print axioms LocalStar.Rootless.p58_shell_root_fixed
#print axioms LocalStar.Rootless.p58_shell_root_unit
#print axioms LocalStar.Rootless.p58_step_pair
#print axioms LocalStar.Rootless.r164HaarRate_step
#print axioms LocalStar.Rootless.r167BinaryWeightQ
#print axioms LocalStar.Rootless.r181HaarCumulativeCount_closed
#print axioms LocalStar.Rootless.r181ResponseEval
#print axioms LocalStar.Rootless.r181ZetaTwoPartial_closed
#print axioms LocalStar.Rootless.r182CountingTotal_closed
#print axioms LocalStar.Rootless.r182CountingTotal_rate
#print axioms LocalStar.Rootless.r182Counting_interval
#print axioms LocalStar.Rootless.r186ImplicitStep_balanced
#print axioms LocalStar.Rootless.r186ImplicitStep_commutes_core
#print axioms LocalStar.Rootless.r186ImplicitStep_inverse_core
#print axioms LocalStar.Rootless.r186Implicit_constant
#print axioms LocalStar.Rootless.r186Implicit_le_one
#print axioms LocalStar.Rootless.r186Implicit_nonneg
#print axioms LocalStar.Rootless.r235_response_no_positive_period
#print axioms LocalStar.Rootless.r249C_lambda_closed
#print axioms LocalStar.Rootless.r250_mode_no_period_noninteger
#print axioms LocalStar.cnnaDynamicPivotDefect
#print axioms LocalStar.cnnaStarDynamicDefectNumerator
