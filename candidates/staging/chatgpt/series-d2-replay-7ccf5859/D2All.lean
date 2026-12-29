import D2Window
import D2Scale
import D2Bank
import D2Relative
import D2Normal
import AnglePair
import AngleGlobal
import AngleDyadic
import AngleNames
import AngleRefinement
import AngleLimit
import D2Tangent
import AngleCheck
import D2Arc
import D2ArcCost
import D2Power
import D2Mesh
import D2Final

#check CNNA.NativeEuler.estimate
#print axioms CNNA.NativeEuler.estimate
#check CNNA.NativeEuler.scaled_exists
#print axioms CNNA.NativeEuler.scaled_exists
#check CNNA.NativeEuler.exp_unique
#print axioms CNNA.NativeEuler.exp_unique
#check CNNA.NativeEuler.scaled_survival
#print axioms CNNA.NativeEuler.scaled_survival
#check CNNA.HeldBudget.actual_budget
#print axioms CNNA.HeldBudget.actual_budget
#check CNNA.HeldRefinement.actual_cost_split
#print axioms CNNA.HeldRefinement.actual_cost_split
#check CNNA.HeldTurns.bank_reaches
#print axioms CNNA.HeldTurns.bank_reaches
#check CNNA.SeriesD2Window.loss
#print axioms CNNA.SeriesD2Window.loss
#check CNNA.SeriesD2Window.finite_error
#print axioms CNNA.SeriesD2Window.finite_error
#check CNNA.SeriesD2Window.simultaneous
#print axioms CNNA.SeriesD2Window.simultaneous
#check CNNA.SeriesD2Scale.oct
#print axioms CNNA.SeriesD2Scale.oct
#check CNNA.SeriesD2Scale.rate
#print axioms CNNA.SeriesD2Scale.rate
#check CNNA.SeriesD2Scale.width_inverse
#print axioms CNNA.SeriesD2Scale.width_inverse
#check CNNA.SeriesD2Scale.width_time
#print axioms CNNA.SeriesD2Scale.width_time
#check CNNA.SeriesD2Scale.width_gap
#print axioms CNNA.SeriesD2Scale.width_gap
#check CNNA.SeriesD2Scale.rate_formula
#print axioms CNNA.SeriesD2Scale.rate_formula
#check CNNA.SeriesD2Scale.rate_limit
#print axioms CNNA.SeriesD2Scale.rate_limit
#check CNNA.SeriesD2Scale.amplitude_limit
#print axioms CNNA.SeriesD2Scale.amplitude_limit
#check CNNA.SeriesD2Scale.base_scale
#print axioms CNNA.SeriesD2Scale.base_scale
#check CNNA.SeriesD2Scale.cost
#print axioms CNNA.SeriesD2Scale.cost
#check CNNA.SeriesD2Scale.scaled_cost
#print axioms CNNA.SeriesD2Scale.scaled_cost
#check CNNA.SeriesD2Scale.weighted_limit
#print axioms CNNA.SeriesD2Scale.weighted_limit
#check CNNA.SeriesD2Bank.paid
#print axioms CNNA.SeriesD2Bank.paid
#check CNNA.SeriesD2Bank.chord_order
#print axioms CNNA.SeriesD2Bank.chord_order
#check CNNA.SeriesD2Bank.uniform_chords
#print axioms CNNA.SeriesD2Bank.uniform_chords
#check CNNA.SeriesD2Bank.uniform_run
#print axioms CNNA.SeriesD2Bank.uniform_run
#check CNNA.SeriesD2Bank.signed_endpoint
#print axioms CNNA.SeriesD2Bank.signed_endpoint
#check CNNA.SeriesD2Relative.Capped
#print axioms CNNA.SeriesD2Relative.Capped
#check CNNA.SeriesD2Relative.back
#print axioms CNNA.SeriesD2Relative.back
#check CNNA.SeriesD2Relative.back_limit
#print axioms CNNA.SeriesD2Relative.back_limit
#check CNNA.SeriesD2Relative.back_nonneg
#print axioms CNNA.SeriesD2Relative.back_nonneg
#check CNNA.SeriesD2Relative.bare
#print axioms CNNA.SeriesD2Relative.bare
#check CNNA.SeriesD2Relative.bare_limit
#print axioms CNNA.SeriesD2Relative.bare_limit
#check CNNA.SeriesD2Relative.bounded_iff
#print axioms CNNA.SeriesD2Relative.bounded_iff
#check CNNA.SeriesD2Relative.cancel_den
#print axioms CNNA.SeriesD2Relative.cancel_den
#check CNNA.SeriesD2Relative.den
#print axioms CNNA.SeriesD2Relative.den
#check CNNA.SeriesD2Relative.den_limit
#print axioms CNNA.SeriesD2Relative.den_limit
#check CNNA.SeriesD2Relative.den_lower
#print axioms CNNA.SeriesD2Relative.den_lower
#check CNNA.SeriesD2Relative.normalize
#print axioms CNNA.SeriesD2Relative.normalize
#check CNNA.SeriesD2Relative.realize
#print axioms CNNA.SeriesD2Relative.realize
#check CNNA.SeriesD2Relative.relative
#print axioms CNNA.SeriesD2Relative.relative
#check CNNA.SeriesD2Relative.relative_limit
#print axioms CNNA.SeriesD2Relative.relative_limit
#check CNNA.SeriesD2Relative.relative_nn
#print axioms CNNA.SeriesD2Relative.relative_nn
#check CNNA.SeriesD2Relative.work
#print axioms CNNA.SeriesD2Relative.work
#check CNNA.SeriesD2Relative.work_of_relative
#print axioms CNNA.SeriesD2Relative.work_of_relative
#check CNNA.SeriesD2Normal.coefficient_bounds
#print axioms CNNA.SeriesD2Normal.coefficient_bounds
#check CNNA.SeriesD2Normal.emitted
#print axioms CNNA.SeriesD2Normal.emitted
#check CNNA.SeriesD2Normal.emitted_factor
#print axioms CNNA.SeriesD2Normal.emitted_factor
#check CNNA.SeriesD2Normal.emitted_bounds
#print axioms CNNA.SeriesD2Normal.emitted_bounds
#check CNNA.SeriesD2Normal.share
#print axioms CNNA.SeriesD2Normal.share
#check CNNA.SeriesD2Normal.share_spec
#print axioms CNNA.SeriesD2Normal.share_spec
#check CNNA.SeriesD2Normal.share_bounds
#print axioms CNNA.SeriesD2Normal.share_bounds
#check CNNA.SeriesD2Normal.normalized_cost
#print axioms CNNA.SeriesD2Normal.normalized_cost
#check CNNA.SeriesD2Normal.chord_nonneg
#print axioms CNNA.SeriesD2Normal.chord_nonneg
#check CNNA.SeriesD2Normal.scaled_chord_nonneg
#print axioms CNNA.SeriesD2Normal.scaled_chord_nonneg
#check CNNA.SeriesD2Normal.two_sided
#print axioms CNNA.SeriesD2Normal.two_sided
#check CNNA.SeriesD2Normal.emitted_limit
#print axioms CNNA.SeriesD2Normal.emitted_limit
#check CNNA.SeriesD2Normal.inverse_limit
#print axioms CNNA.SeriesD2Normal.inverse_limit
#check CNNA.SeriesD2Normal.normalized_limit
#print axioms CNNA.SeriesD2Normal.normalized_limit
#check CNNA.D2AnglePair.chord
#print axioms CNNA.D2AnglePair.chord
#check CNNA.D2AnglePair.chord_nonneg
#print axioms CNNA.D2AnglePair.chord_nonneg
#check CNNA.D2AnglePair.chord_linear
#print axioms CNNA.D2AnglePair.chord_linear
#check CNNA.D2AnglePair.undo
#print axioms CNNA.D2AnglePair.undo
#check CNNA.D2AnglePair.undo_rev
#print axioms CNNA.D2AnglePair.undo_rev
#check CNNA.D2AnglePair.relative
#print axioms CNNA.D2AnglePair.relative
#check CNNA.D2AnglePair.split_pair
#print axioms CNNA.D2AnglePair.split_pair
#check CNNA.D2AnglePair.pair_excess
#print axioms CNNA.D2AnglePair.pair_excess
#check CNNA.D2AnglePair.pair_min
#print axioms CNNA.D2AnglePair.pair_min
#check CNNA.D2AnglePair.root_unit
#print axioms CNNA.D2AnglePair.root_unit
#check CNNA.D2AnglePair.directed_root
#print axioms CNNA.D2AnglePair.directed_root
#check CNNA.D2AnglePair.signed_pair_min
#print axioms CNNA.D2AnglePair.signed_pair_min
#check CNNA.D2AnglePair.common_chord
#print axioms CNNA.D2AnglePair.common_chord
#check CNNA.D2AnglePair.pairStream
#print axioms CNNA.D2AnglePair.pairStream
#check CNNA.D2AnglePair.pair_stream_unit
#print axioms CNNA.D2AnglePair.pair_stream_unit
#check CNNA.D2AnglePair.pair_stream_chord
#print axioms CNNA.D2AnglePair.pair_stream_chord
#check CNNA.D2AnglePair.pair_stream_reaches
#print axioms CNNA.D2AnglePair.pair_stream_reaches
#check CNNA.D2AnglePair.bank_pair_min
#print axioms CNNA.D2AnglePair.bank_pair_min
#check CNNA.D2AnglePair.WeakSign
#print axioms CNNA.D2AnglePair.WeakSign
#check CNNA.D2AnglePair.PrincipalPairRoot
#print axioms CNNA.D2AnglePair.PrincipalPairRoot
#check CNNA.D2AnglePair.principal_of_weak_sign
#print axioms CNNA.D2AnglePair.principal_of_weak_sign
#check CNNA.D2AnglePair.weak_sign_of_principal
#print axioms CNNA.D2AnglePair.weak_sign_of_principal
#check CNNA.D2AnglePair.principal_iff_weak_sign
#print axioms CNNA.D2AnglePair.principal_iff_weak_sign
#check CNNA.D2AnglePair.weak_sign_total
#print axioms CNNA.D2AnglePair.weak_sign_total
#check CNNA.D2AnglePair.weak_sign_zero_product
#print axioms CNNA.D2AnglePair.weak_sign_zero_product
#check CNNA.D2AnglePair.principal_requires_pair_llpo
#print axioms CNNA.D2AnglePair.principal_requires_pair_llpo
#check CNNA.D2AnglePair.weak_sign_of_pair_llpo
#print axioms CNNA.D2AnglePair.weak_sign_of_pair_llpo
#check CNNA.D2AnglePair.principal_iff_pair_llpo
#print axioms CNNA.D2AnglePair.principal_iff_pair_llpo
#check CNNA.D2AngleGlobal.term
#print axioms CNNA.D2AngleGlobal.term
#check CNNA.D2AngleGlobal.qform
#print axioms CNNA.D2AngleGlobal.qform
#check CNNA.D2AngleGlobal.ground_step
#print axioms CNNA.D2AngleGlobal.ground_step
#check CNNA.D2AngleGlobal.ground_prefix
#print axioms CNNA.D2AngleGlobal.ground_prefix
#check CNNA.D2AngleGlobal.ground_nonneg
#print axioms CNNA.D2AngleGlobal.ground_nonneg
#check CNNA.D2AngleGlobal.dot
#print axioms CNNA.D2AngleGlobal.dot
#check CNNA.D2AngleGlobal.boundary
#print axioms CNNA.D2AngleGlobal.boundary
#check CNNA.D2AngleGlobal.vterm
#print axioms CNNA.D2AngleGlobal.vterm
#check CNNA.D2AngleGlobal.local_balance
#print axioms CNNA.D2AngleGlobal.local_balance
#check CNNA.D2AngleGlobal.ref
#print axioms CNNA.D2AngleGlobal.ref
#check CNNA.D2AngleGlobal.diff
#print axioms CNNA.D2AngleGlobal.diff
#check CNNA.D2AngleGlobal.flux
#print axioms CNNA.D2AngleGlobal.flux
#check CNNA.D2AngleGlobal.ref_step
#print axioms CNNA.D2AngleGlobal.ref_step
#check CNNA.D2AngleGlobal.diff_zero
#print axioms CNNA.D2AngleGlobal.diff_zero
#check CNNA.D2AngleGlobal.boundary_zero
#print axioms CNNA.D2AngleGlobal.boundary_zero
#check CNNA.D2AngleGlobal.cost_balance
#print axioms CNNA.D2AngleGlobal.cost_balance
#check CNNA.D2AngleGlobal.ref_recurrence
#print axioms CNNA.D2AngleGlobal.ref_recurrence
#check CNNA.D2AngleGlobal.ground
#print axioms CNNA.D2AngleGlobal.ground
#check CNNA.D2AngleGlobal.ground_zero
#print axioms CNNA.D2AngleGlobal.ground_zero
#check CNNA.D2AngleGlobal.ground_rec
#print axioms CNNA.D2AngleGlobal.ground_rec
#check CNNA.D2AngleGlobal.ShortArc
#print axioms CNNA.D2AngleGlobal.ShortArc
#check CNNA.D2AngleGlobal.diff_end
#print axioms CNNA.D2AngleGlobal.diff_end
#check CNNA.D2AngleGlobal.global_min
#print axioms CNNA.D2AngleGlobal.global_min
#check CNNA.D2AngleGlobal.chord_sum_nonneg
#print axioms CNNA.D2AngleGlobal.chord_sum_nonneg
#check CNNA.D2AngleGlobal.chord_sum_one
#print axioms CNNA.D2AngleGlobal.chord_sum_one
#check CNNA.D2AngleGlobal.global_min_or_one
#print axioms CNNA.D2AngleGlobal.global_min_or_one
#check CNNA.D2AngleGlobal.turns
#print axioms CNNA.D2AngleGlobal.turns
#check CNNA.D2AngleGlobal.turns_unit
#print axioms CNNA.D2AngleGlobal.turns_unit
#check CNNA.D2AngleGlobal.turns_chords
#print axioms CNNA.D2AngleGlobal.turns_chords
#check CNNA.D2AngleGlobal.turns_desired
#print axioms CNNA.D2AngleGlobal.turns_desired
#check CNNA.D2AngleGlobal.bank_global_min
#print axioms CNNA.D2AngleGlobal.bank_global_min
#check CNNA.D2AngleGlobal.uniform_chords
#print axioms CNNA.D2AngleGlobal.uniform_chords
#check CNNA.D2AngleGlobal.actual_uniform_cost
#print axioms CNNA.D2AngleGlobal.actual_uniform_cost
#check CNNA.D2AngleGlobal.bank_minimum_with_value
#print axioms CNNA.D2AngleGlobal.bank_minimum_with_value
#check CNNA.D2AngleDyadic.half
#print axioms CNNA.D2AngleDyadic.half
#check CNNA.D2AngleDyadic.ref_one
#print axioms CNNA.D2AngleDyadic.ref_one
#check CNNA.D2AngleDyadic.ref_two
#print axioms CNNA.D2AngleDyadic.ref_two
#check CNNA.D2AngleDyadic.unit_modulus
#print axioms CNNA.D2AngleDyadic.unit_modulus
#check CNNA.D2AngleDyadic.half_re_nonneg
#print axioms CNNA.D2AngleDyadic.half_re_nonneg
#check CNNA.D2AngleDyadic.half_re_pos
#print axioms CNNA.D2AngleDyadic.half_re_pos
#check CNNA.D2AngleDyadic.half_im_pos
#print axioms CNNA.D2AngleDyadic.half_im_pos
#check CNNA.D2AngleDyadic.half_square
#print axioms CNNA.D2AngleDyadic.half_square
#check CNNA.D2AngleDyadic.half_ref_double
#print axioms CNNA.D2AngleDyadic.half_ref_double
#check CNNA.D2AngleDyadic.half_ground_double
#print axioms CNNA.D2AngleDyadic.half_ground_double
#check CNNA.D2AngleDyadic.DirectedShort
#print axioms CNNA.D2AngleDyadic.DirectedShort
#check CNNA.D2AngleDyadic.half_short_two
#print axioms CNNA.D2AngleDyadic.half_short_two
#check CNNA.D2AngleDyadic.double_lt_reflect
#print axioms CNNA.D2AngleDyadic.double_lt_reflect
#check CNNA.D2AngleDyadic.odd_lt_reflect
#print axioms CNNA.D2AngleDyadic.odd_lt_reflect
#check CNNA.D2AngleDyadic.double_short
#print axioms CNNA.D2AngleDyadic.double_short
#check CNNA.D2AngleDyadic.half_sign
#print axioms CNNA.D2AngleDyadic.half_sign
#check CNNA.D2AngleDyadic.count
#print axioms CNNA.D2AngleDyadic.count
#check CNNA.D2AngleDyadic.rootAt
#print axioms CNNA.D2AngleDyadic.rootAt
#check CNNA.D2AngleDyadic.count_pos
#print axioms CNNA.D2AngleDyadic.count_pos
#check CNNA.D2AngleDyadic.count_gt_one
#print axioms CNNA.D2AngleDyadic.count_gt_one
#check CNNA.D2AngleDyadic.rootAt_spec
#print axioms CNNA.D2AngleDyadic.rootAt_spec
#check CNNA.D2AngleDyadic.rootAt_short
#print axioms CNNA.D2AngleDyadic.rootAt_short
#check CNNA.D2AngleDyadic.dyadic_minimum
#print axioms CNNA.D2AngleDyadic.dyadic_minimum
#check CNNA.D2AngleDyadic.dyadic_bank_minimum
#print axioms CNNA.D2AngleDyadic.dyadic_bank_minimum
#check CNNA.D2AngleNames.value
#print axioms CNNA.D2AngleNames.value
#check CNNA.D2AngleNames.sqrtName
#print axioms CNNA.D2AngleNames.sqrtName
#check CNNA.D2AngleNames.sqrt_name
#print axioms CNNA.D2AngleNames.sqrt_name
#check CNNA.D2AngleNames.normName
#print axioms CNNA.D2AngleNames.normName
#check CNNA.D2AngleNames.norm_name
#print axioms CNNA.D2AngleNames.norm_name
#check CNNA.D2AngleNames.modulusName
#print axioms CNNA.D2AngleNames.modulusName
#check CNNA.D2AngleNames.modulus_name
#print axioms CNNA.D2AngleNames.modulus_name
#check CNNA.D2AngleNames.halfReName
#print axioms CNNA.D2AngleNames.halfReName
#check CNNA.D2AngleNames.halfImName
#print axioms CNNA.D2AngleNames.halfImName
#check CNNA.D2AngleNames.half_re_name
#print axioms CNNA.D2AngleNames.half_re_name
#check CNNA.D2AngleNames.half_im_name
#print axioms CNNA.D2AngleNames.half_im_name
#check CNNA.D2AngleNames.halfName
#print axioms CNNA.D2AngleNames.halfName
#check CNNA.D2AngleNames.half_name
#print axioms CNNA.D2AngleNames.half_name
#check CNNA.D2AngleNames.rootName
#print axioms CNNA.D2AngleNames.rootName
#check CNNA.D2AngleNames.root_name
#print axioms CNNA.D2AngleNames.root_name
#check CNNA.D2AngleNames.oneName
#print axioms CNNA.D2AngleNames.oneName
#check CNNA.D2AngleNames.mulName
#print axioms CNNA.D2AngleNames.mulName
#check CNNA.D2AngleNames.mul_name
#print axioms CNNA.D2AngleNames.mul_name
#check CNNA.D2AngleNames.powerName
#print axioms CNNA.D2AngleNames.powerName
#check CNNA.D2AngleNames.power_name
#print axioms CNNA.D2AngleNames.power_name
#check CNNA.D2AngleNames.root_power_name
#print axioms CNNA.D2AngleNames.root_power_name
#check CNNA.D2AngleRefinement.divider
#print axioms CNNA.D2AngleRefinement.divider
#check CNNA.D2AngleRefinement.divider_spec
#print axioms CNNA.D2AngleRefinement.divider_spec
#check CNNA.D2AngleRefinement.quotient_step
#print axioms CNNA.D2AngleRefinement.quotient_step
#check CNNA.D2AngleRefinement.approxRoot
#print axioms CNNA.D2AngleRefinement.approxRoot
#check CNNA.D2AngleRefinement.approxRootName
#print axioms CNNA.D2AngleRefinement.approxRootName
#check CNNA.D2AngleRefinement.approx_root_name
#print axioms CNNA.D2AngleRefinement.approx_root_name
#check CNNA.D2AngleRefinement.approx_unit
#print axioms CNNA.D2AngleRefinement.approx_unit
#check CNNA.D2AngleRefinement.approx_step
#print axioms CNNA.D2AngleRefinement.approx_step
#check CNNA.D2AngleRefinement.two
#print axioms CNNA.D2AngleRefinement.two
#check CNNA.D2AngleRefinement.four
#print axioms CNNA.D2AngleRefinement.four
#check CNNA.D2AngleRefinement.halfR
#print axioms CNNA.D2AngleRefinement.halfR
#check CNNA.D2AngleRefinement.quarterR
#print axioms CNNA.D2AngleRefinement.quarterR
#check CNNA.D2AngleRefinement.threeQuarterR
#print axioms CNNA.D2AngleRefinement.threeQuarterR
#check CNNA.D2AngleRefinement.two_nonneg
#print axioms CNNA.D2AngleRefinement.two_nonneg
#check CNNA.D2AngleRefinement.half_pos
#print axioms CNNA.D2AngleRefinement.half_pos
#check CNNA.D2AngleRefinement.quarter_pos
#print axioms CNNA.D2AngleRefinement.quarter_pos
#check CNNA.D2AngleRefinement.three_quarter_nonneg
#print axioms CNNA.D2AngleRefinement.three_quarter_nonneg
#check CNNA.D2AngleRefinement.half_two
#print axioms CNNA.D2AngleRefinement.half_two
#check CNNA.D2AngleRefinement.quarter_two
#print axioms CNNA.D2AngleRefinement.quarter_two
#check CNNA.D2AngleRefinement.half_sq
#print axioms CNNA.D2AngleRefinement.half_sq
#check CNNA.D2AngleRefinement.half_le_three_quarter_sq
#print axioms CNNA.D2AngleRefinement.half_le_three_quarter_sq
#check CNNA.D2AngleRefinement.chord_square
#print axioms CNNA.D2AngleRefinement.chord_square
#check CNNA.D2AngleRefinement.chord_half_le
#print axioms CNNA.D2AngleRefinement.chord_half_le
#check CNNA.D2AngleRefinement.gap
#print axioms CNNA.D2AngleRefinement.gap
#check CNNA.D2AngleRefinement.gap_nonneg
#print axioms CNNA.D2AngleRefinement.gap_nonneg
#check CNNA.D2AngleRefinement.gap_sq
#print axioms CNNA.D2AngleRefinement.gap_sq
#check CNNA.D2AngleRefinement.gap_chord_step
#print axioms CNNA.D2AngleRefinement.gap_chord_step
#check CNNA.D2AngleRefinement.gap_step
#print axioms CNNA.D2AngleRefinement.gap_step
#check CNNA.D2AngleRefinement.gap_double_step
#print axioms CNNA.D2AngleRefinement.gap_double_step
#check CNNA.D2AngleRefinement.three_quarter_le_one
#print axioms CNNA.D2AngleRefinement.three_quarter_le_one
#check CNNA.D2AngleRefinement.four_nonneg
#print axioms CNNA.D2AngleRefinement.four_nonneg
#check CNNA.D2AngleRefinement.gap_monostep
#print axioms CNNA.D2AngleRefinement.gap_monostep
#check CNNA.D2AngleRefinement.gap_mono
#print axioms CNNA.D2AngleRefinement.gap_mono
#check CNNA.D2AngleRefinement.gap_zero_le
#print axioms CNNA.D2AngleRefinement.gap_zero_le
#check CNNA.D2AngleRefinement.eps_double
#print axioms CNNA.D2AngleRefinement.eps_double
#check CNNA.D2AngleRefinement.gap_even
#print axioms CNNA.D2AngleRefinement.gap_even
#check CNNA.D2AngleRefinement.budget
#print axioms CNNA.D2AngleRefinement.budget
#check CNNA.D2AngleRefinement.budget_nonneg
#print axioms CNNA.D2AngleRefinement.budget_nonneg
#check CNNA.D2AngleRefinement.budget_step
#print axioms CNNA.D2AngleRefinement.budget_step
#check CNNA.D2AngleRefinement.sub_eq_chord
#print axioms CNNA.D2AngleRefinement.sub_eq_chord
#check CNNA.D2AngleRefinement.step_norm_sq
#print axioms CNNA.D2AngleRefinement.step_norm_sq
#check CNNA.D2AngleRefinement.coordinates_le
#print axioms CNNA.D2AngleRefinement.coordinates_le
#check CNNA.D2AngleRefinement.coord
#print axioms CNNA.D2AngleRefinement.coord
#check CNNA.D2AngleRefinement.coordinate_step
#print axioms CNNA.D2AngleRefinement.coordinate_step
#check CNNA.D2AngleRefinement.coordinate_tail
#print axioms CNNA.D2AngleRefinement.coordinate_tail
#check CNNA.D2AngleRefinement.modulus
#print axioms CNNA.D2AngleRefinement.modulus
#check CNNA.D2AngleRefinement.budget_small
#print axioms CNNA.D2AngleRefinement.budget_small
#check CNNA.D2AngleRefinement.coord_cauchy
#print axioms CNNA.D2AngleRefinement.coord_cauchy
#check CNNA.D2AngleRefinement.coordName
#print axioms CNNA.D2AngleRefinement.coordName
#check CNNA.D2AngleRefinement.coord_name
#print axioms CNNA.D2AngleRefinement.coord_name
#check CNNA.D2AngleRefinement.tower
#print axioms CNNA.D2AngleRefinement.tower
#check CNNA.D2AngleRefinement.rootLimit
#print axioms CNNA.D2AngleRefinement.rootLimit
#check CNNA.D2AngleRefinement.root_limit_converges
#print axioms CNNA.D2AngleRefinement.root_limit_converges
#check CNNA.D2AngleLimit.conv_const
#print axioms CNNA.D2AngleLimit.conv_const
#check CNNA.D2AngleLimit.conv_unique
#print axioms CNNA.D2AngleLimit.conv_unique
#check CNNA.D2AngleLimit.conv_unit
#print axioms CNNA.D2AngleLimit.conv_unit
#check CNNA.D2AngleLimit.gap_le_eps
#print axioms CNNA.D2AngleLimit.gap_le_eps
#check CNNA.D2AngleLimit.root_at_converges
#print axioms CNNA.D2AngleLimit.root_at_converges
#check CNNA.D2AngleLimit.ref_add
#print axioms CNNA.D2AngleLimit.ref_add
#check CNNA.D2AngleLimit.ref_power
#print axioms CNNA.D2AngleLimit.ref_power
#check CNNA.D2AngleLimit.ref_conv
#print axioms CNNA.D2AngleLimit.ref_conv
#check CNNA.D2AngleLimit.ref_one_all
#print axioms CNNA.D2AngleLimit.ref_one_all
#check CNNA.D2AngleLimit.finite_power_uniform
#print axioms CNNA.D2AngleLimit.finite_power_uniform
#check CNNA.D2AngleLimit.rest_converges
#print axioms CNNA.D2AngleLimit.rest_converges
#check CNNA.D2AngleLimit.approximation_product
#print axioms CNNA.D2AngleLimit.approximation_product
#check CNNA.D2AngleLimit.root_limit_unit
#print axioms CNNA.D2AngleLimit.root_limit_unit
#check CNNA.D2AngleLimit.root_limit_endpoint
#print axioms CNNA.D2AngleLimit.root_limit_endpoint
#check CNNA.D2AngleLimit.dyadic_ground_nonneg
#print axioms CNNA.D2AngleLimit.dyadic_ground_nonneg
#check CNNA.D2AngleLimit.approx_ground
#print axioms CNNA.D2AngleLimit.approx_ground
#check CNNA.D2AngleLimit.approx_ground_nonneg
#print axioms CNNA.D2AngleLimit.approx_ground_nonneg
#check CNNA.D2AngleLimit.ground_conv
#print axioms CNNA.D2AngleLimit.ground_conv
#check CNNA.D2AngleLimit.root_limit_ground_nonneg
#print axioms CNNA.D2AngleLimit.root_limit_ground_nonneg
#check CNNA.D2AngleLimit.approx_real_nonneg
#print axioms CNNA.D2AngleLimit.approx_real_nonneg
#check CNNA.D2AngleLimit.root_limit_real_nonneg
#print axioms CNNA.D2AngleLimit.root_limit_real_nonneg
#check CNNA.D2AngleLimit.ground_first_square
#print axioms CNNA.D2AngleLimit.ground_first_square
#check CNNA.D2AngleLimit.chord_le_ground
#print axioms CNNA.D2AngleLimit.chord_le_ground
#check CNNA.D2AngleLimit.power_step_norm
#print axioms CNNA.D2AngleLimit.power_step_norm
#check CNNA.D2AngleLimit.power_real_bound
#print axioms CNNA.D2AngleLimit.power_real_bound
#check CNNA.D2AngleLimit.first_ground_positive
#print axioms CNNA.D2AngleLimit.first_ground_positive
#check CNNA.D2AngleLimit.interior_positive
#print axioms CNNA.D2AngleLimit.interior_positive
#check CNNA.D2AngleLimit.root_limit_short
#print axioms CNNA.D2AngleLimit.root_limit_short
#check CNNA.D2AngleLimit.signed_short_root
#print axioms CNNA.D2AngleLimit.signed_short_root
#check CNNA.D2AngleLimit.signed_global_attainment
#print axioms CNNA.D2AngleLimit.signed_global_attainment
#check CNNA.D2AngleLimit.signed_bank_attainment
#print axioms CNNA.D2AngleLimit.signed_bank_attainment
#check CNNA.D2AngleLimit.unit_real_one
#print axioms CNNA.D2AngleLimit.unit_real_one
#check CNNA.D2AngleLimit.half_one
#print axioms CNNA.D2AngleLimit.half_one
#check CNNA.D2AngleLimit.root_at_one
#print axioms CNNA.D2AngleLimit.root_at_one
#check CNNA.D2AngleLimit.root_limit_one
#print axioms CNNA.D2AngleLimit.root_limit_one
#check CNNA.D2AngleLimit.root_limit_global
#print axioms CNNA.D2AngleLimit.root_limit_global
#check CNNA.D2AngleLimit.signed_attainment_total
#print axioms CNNA.D2AngleLimit.signed_attainment_total
#check CNNA.D2AngleLimit.signed_bank_attainment_total
#print axioms CNNA.D2AngleLimit.signed_bank_attainment_total
#check CNNA.SeriesD2Tangent.upper
#print axioms CNNA.SeriesD2Tangent.upper
#check CNNA.SeriesD2Tangent.cancel_two
#print axioms CNNA.SeriesD2Tangent.cancel_two
#check CNNA.SeriesD2Tangent.turn_identity
#print axioms CNNA.SeriesD2Tangent.turn_identity
#check CNNA.SeriesD2Tangent.drive
#print axioms CNNA.SeriesD2Tangent.drive
#check CNNA.SeriesD2Tangent.factor
#print axioms CNNA.SeriesD2Tangent.factor
#check CNNA.SeriesD2Tangent.tangent
#print axioms CNNA.SeriesD2Tangent.tangent
#check CNNA.SeriesD2Tangent.identity
#print axioms CNNA.SeriesD2Tangent.identity
#check CNNA.SeriesD2Tangent.work_limit
#print axioms CNNA.SeriesD2Tangent.work_limit
#check CNNA.SeriesD2Tangent.normalized_limit
#print axioms CNNA.SeriesD2Tangent.normalized_limit
#check CNNA.SeriesD2Tangent.inlet_limit
#print axioms CNNA.SeriesD2Tangent.inlet_limit
#check CNNA.D2AngleCheck.UniformPairAttained
#print axioms CNNA.D2AngleCheck.UniformPairAttained
#check CNNA.D2AngleCheck.neg_unit
#print axioms CNNA.D2AngleCheck.neg_unit
#check CNNA.D2AngleCheck.neg_square
#print axioms CNNA.D2AngleCheck.neg_square
#check CNNA.D2AngleCheck.re_nonneg_of_min
#print axioms CNNA.D2AngleCheck.re_nonneg_of_min
#check CNNA.D2AngleCheck.attained_iff_pair_llpo
#print axioms CNNA.D2AngleCheck.attained_iff_pair_llpo
#check CNNA.SeriesD2Arc.halve_identity
#print axioms CNNA.SeriesD2Arc.halve_identity
#check CNNA.SeriesD2Arc.halve_gap
#print axioms CNNA.SeriesD2Arc.halve_gap
#check CNNA.SeriesD2Arc.square_bound
#print axioms CNNA.SeriesD2Arc.square_bound
#check CNNA.SeriesD2Arc.scalar_step
#print axioms CNNA.SeriesD2Arc.scalar_step
#check CNNA.SeriesD2Arc.width
#print axioms CNNA.SeriesD2Arc.width
#check CNNA.SeriesD2Arc.delta
#print axioms CNNA.SeriesD2Arc.delta
#check CNNA.SeriesD2Arc.energy
#print axioms CNNA.SeriesD2Arc.energy
#check CNNA.SeriesD2Arc.radius
#print axioms CNNA.SeriesD2Arc.radius
#check CNNA.SeriesD2Arc.weight_step
#print axioms CNNA.SeriesD2Arc.weight_step
#check CNNA.SeriesD2Arc.bracket_step
#print axioms CNNA.SeriesD2Arc.bracket_step
#check CNNA.SeriesD2Arc.enclose
#print axioms CNNA.SeriesD2Arc.enclose
#check CNNA.SeriesD2Arc.shrink
#print axioms CNNA.SeriesD2Arc.shrink
#check CNNA.SeriesD2Arc.cauchy
#print axioms CNNA.SeriesD2Arc.cauchy
#check CNNA.SeriesD2Arc.chordName
#print axioms CNNA.SeriesD2Arc.chordName
#check CNNA.SeriesD2Arc.chord_name
#print axioms CNNA.SeriesD2Arc.chord_name
#check CNNA.SeriesD2Arc.energyName
#print axioms CNNA.SeriesD2Arc.energyName
#check CNNA.SeriesD2Arc.energy_name
#print axioms CNNA.SeriesD2Arc.energy_name
#check CNNA.SeriesD2Arc.limit_exists
#print axioms CNNA.SeriesD2Arc.limit_exists
#check CNNA.SeriesD2Arc.limit_enclosure
#print axioms CNNA.SeriesD2Arc.limit_enclosure
#check CNNA.SeriesD2ArcCost.Escapes
#print axioms CNNA.SeriesD2ArcCost.Escapes
#check CNNA.SeriesD2ArcCost.restrict_limit
#print axioms CNNA.SeriesD2ArcCost.restrict_limit
#check CNNA.SeriesD2ArcCost.row
#print axioms CNNA.SeriesD2ArcCost.row
#check CNNA.SeriesD2ArcCost.scaled
#print axioms CNNA.SeriesD2ArcCost.scaled
#check CNNA.SeriesD2ArcCost.relativeCost
#print axioms CNNA.SeriesD2ArcCost.relativeCost
#check CNNA.SeriesD2ArcCost.scale_identity
#print axioms CNNA.SeriesD2ArcCost.scale_identity
#check CNNA.SeriesD2ArcCost.cost_identity
#print axioms CNNA.SeriesD2ArcCost.cost_identity
#check CNNA.SeriesD2ArcCost.cost_limit
#print axioms CNNA.SeriesD2ArcCost.cost_limit
#check CNNA.SeriesD2ArcCost.dyadic_cost
#print axioms CNNA.SeriesD2ArcCost.dyadic_cost
#check CNNA.SeriesD2ArcCost.inlet
#print axioms CNNA.SeriesD2ArcCost.inlet
#check CNNA.SeriesD2Power.sq
#print axioms CNNA.SeriesD2Power.sq
#check CNNA.SeriesD2Power.second
#print axioms CNNA.SeriesD2Power.second
#check CNNA.SeriesD2Power.convex_bound
#print axioms CNNA.SeriesD2Power.convex_bound
#check CNNA.SeriesD2Power.ref_unit
#print axioms CNNA.SeriesD2Power.ref_unit
#check CNNA.SeriesD2Power.chord_rec
#print axioms CNNA.SeriesD2Power.chord_rec
#check CNNA.SeriesD2Power.raw
#print axioms CNNA.SeriesD2Power.raw
#check CNNA.SeriesD2Power.defect
#print axioms CNNA.SeriesD2Power.defect
#check CNNA.SeriesD2Power.second_diff
#print axioms CNNA.SeriesD2Power.second_diff
#check CNNA.SeriesD2Power.defect_step
#print axioms CNNA.SeriesD2Power.defect_step
#check CNNA.SeriesD2Power.raw_zero
#print axioms CNNA.SeriesD2Power.raw_zero
#check CNNA.SeriesD2Power.initial
#print axioms CNNA.SeriesD2Power.initial
#check CNNA.SeriesD2Power.defect_nn
#print axioms CNNA.SeriesD2Power.defect_nn
#check CNNA.SeriesD2Power.raw_square
#print axioms CNNA.SeriesD2Power.raw_square
#check CNNA.SeriesD2Power.defect_upper
#print axioms CNNA.SeriesD2Power.defect_upper
#check CNNA.SeriesD2Power.power_bracket
#print axioms CNNA.SeriesD2Power.power_bracket
#check CNNA.SeriesD2Mesh.limit_le
#print axioms CNNA.SeriesD2Mesh.limit_le
#check CNNA.SeriesD2Mesh.succ_limit
#print axioms CNNA.SeriesD2Mesh.succ_limit
#check CNNA.SeriesD2Mesh.eps_inv
#print axioms CNNA.SeriesD2Mesh.eps_inv
#check CNNA.SeriesD2Mesh.remainder
#print axioms CNNA.SeriesD2Mesh.remainder
#check CNNA.SeriesD2Mesh.fraction
#print axioms CNNA.SeriesD2Mesh.fraction
#check CNNA.SeriesD2Mesh.fraction_exact
#print axioms CNNA.SeriesD2Mesh.fraction_exact
#check CNNA.SeriesD2Mesh.fraction_limit
#print axioms CNNA.SeriesD2Mesh.fraction_limit
#check CNNA.SeriesD2Mesh.scaledApprox
#print axioms CNNA.SeriesD2Mesh.scaledApprox
#check CNNA.SeriesD2Mesh.productApprox
#print axioms CNNA.SeriesD2Mesh.productApprox
#check CNNA.SeriesD2Mesh.product_exact
#print axioms CNNA.SeriesD2Mesh.product_exact
#check CNNA.SeriesD2Mesh.approximation
#print axioms CNNA.SeriesD2Mesh.approximation
#check CNNA.SeriesD2Mesh.approximants_limit
#print axioms CNNA.SeriesD2Mesh.approximants_limit
#check CNNA.SeriesD2Mesh.polygon
#print axioms CNNA.SeriesD2Mesh.polygon
#check CNNA.SeriesD2Mesh.polygon_error
#print axioms CNNA.SeriesD2Mesh.polygon_error
#check CNNA.SeriesD2Final.squeeze
#print axioms CNNA.SeriesD2Final.squeeze
#check CNNA.SeriesD2Final.shrinker
#print axioms CNNA.SeriesD2Final.shrinker
#check CNNA.SeriesD2Final.shrinker_time
#print axioms CNNA.SeriesD2Final.shrinker_time
#check CNNA.SeriesD2Final.shrinker_limit
#print axioms CNNA.SeriesD2Final.shrinker_limit
#check CNNA.SeriesD2Final.weighted
#print axioms CNNA.SeriesD2Final.weighted
#check CNNA.SeriesD2Final.geometric_limit
#print axioms CNNA.SeriesD2Final.geometric_limit
#check CNNA.SeriesD2Final.attained_limit
#print axioms CNNA.SeriesD2Final.attained_limit
