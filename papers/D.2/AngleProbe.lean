import AngleDyadic
import AngleNames
import AngleLimit
import AngleRefinement
import AngleCheck
import D2Tangent
import D2Arc
import D2Power
import D2Mesh
import D2Final
import D2ArcCost

#check CNNA.D2AngleGlobal.cost_balance
#print axioms CNNA.D2AngleGlobal.cost_balance
#check CNNA.D2AngleGlobal.ground_rec
#print axioms CNNA.D2AngleGlobal.ground_rec
#check CNNA.D2AngleGlobal.ground_prefix
#print axioms CNNA.D2AngleGlobal.ground_prefix
#check CNNA.D2AngleGlobal.ground_nonneg
#print axioms CNNA.D2AngleGlobal.ground_nonneg
#check CNNA.D2AngleGlobal.ShortArc
#print axioms CNNA.D2AngleGlobal.ShortArc
#check CNNA.D2AngleGlobal.global_min_or_one
#print axioms CNNA.D2AngleGlobal.global_min_or_one
#check CNNA.D2AngleGlobal.turns_desired
#print axioms CNNA.D2AngleGlobal.turns_desired
#check CNNA.D2AngleGlobal.bank_minimum_with_value
#print axioms CNNA.D2AngleGlobal.bank_minimum_with_value
#check CNNA.D2AngleDyadic.rootAt_spec
#print axioms CNNA.D2AngleDyadic.rootAt_spec
#check CNNA.D2AngleDyadic.double_short
#print axioms CNNA.D2AngleDyadic.double_short
#check CNNA.D2AngleDyadic.rootAt_short
#print axioms CNNA.D2AngleDyadic.rootAt_short
#check CNNA.D2AngleDyadic.dyadic_bank_minimum
#print axioms CNNA.D2AngleDyadic.dyadic_bank_minimum
#check CNNA.D2AngleNames.root_power_name
#print axioms CNNA.D2AngleNames.root_power_name
#check CNNA.D2AnglePair.PrincipalPairRoot
#print axioms CNNA.D2AnglePair.PrincipalPairRoot
#check CNNA.D2AnglePair.principal_iff_weak_sign
#print axioms CNNA.D2AnglePair.principal_iff_weak_sign
#check CNNA.D2AnglePair.principal_iff_pair_llpo
#print axioms CNNA.D2AnglePair.principal_iff_pair_llpo
#check TreeR.CL43PairLLPO
#print axioms TreeR.CL43PairLLPO
#check CNNA.D2AngleLimit.signed_attainment_total
#print axioms CNNA.D2AngleLimit.signed_attainment_total
#check CNNA.D2AngleLimit.signed_bank_attainment_total
#print axioms CNNA.D2AngleLimit.signed_bank_attainment_total
#check CNNA.D2AngleRefinement.divider_spec
#print axioms CNNA.D2AngleRefinement.divider_spec
#check CNNA.D2AngleRefinement.quotient_step
#print axioms CNNA.D2AngleRefinement.quotient_step
#check CNNA.D2AngleRefinement.approx_step
#print axioms CNNA.D2AngleRefinement.approx_step
#check CNNA.D2AngleRefinement.gap_double_step
#print axioms CNNA.D2AngleRefinement.gap_double_step
#check CNNA.D2AngleRefinement.coordinate_tail
#print axioms CNNA.D2AngleRefinement.coordinate_tail
#check CNNA.D2AngleRefinement.coord_cauchy
#print axioms CNNA.D2AngleRefinement.coord_cauchy
#check CNNA.D2AngleRefinement.root_limit_converges
#print axioms CNNA.D2AngleRefinement.root_limit_converges
#check CNNA.D2AngleLimit.approximation_product
#print axioms CNNA.D2AngleLimit.approximation_product
#check CNNA.D2AngleLimit.root_limit_unit
#print axioms CNNA.D2AngleLimit.root_limit_unit
#check CNNA.D2AngleLimit.root_limit_endpoint
#print axioms CNNA.D2AngleLimit.root_limit_endpoint
#check CNNA.D2AngleLimit.root_limit_ground_nonneg
#print axioms CNNA.D2AngleLimit.root_limit_ground_nonneg
#check CNNA.D2AngleLimit.root_limit_real_nonneg
#print axioms CNNA.D2AngleLimit.root_limit_real_nonneg
#check CNNA.D2AngleLimit.first_ground_positive
#print axioms CNNA.D2AngleLimit.first_ground_positive
#check CNNA.D2AngleLimit.interior_positive
#print axioms CNNA.D2AngleLimit.interior_positive
#check CNNA.D2AngleLimit.root_limit_short
#print axioms CNNA.D2AngleLimit.root_limit_short
#check CNNA.D2AngleLimit.root_limit_one
#print axioms CNNA.D2AngleLimit.root_limit_one
#check CNNA.D2AngleLimit.root_limit_global
#print axioms CNNA.D2AngleLimit.root_limit_global
#check CNNA.D2AngleCheck.re_nonneg_of_min
#print axioms CNNA.D2AngleCheck.re_nonneg_of_min
#check CNNA.D2AngleCheck.attained_iff_pair_llpo
#print axioms CNNA.D2AngleCheck.attained_iff_pair_llpo
#check CNNA.SeriesD2Tangent.identity
#print axioms CNNA.SeriesD2Tangent.identity
#check CNNA.SeriesD2Tangent.cancel_two
#print axioms CNNA.SeriesD2Tangent.cancel_two
#check CNNA.SeriesD2Tangent.normalized_limit
#print axioms CNNA.SeriesD2Tangent.normalized_limit
#check CNNA.SeriesD2Tangent.inlet_limit
#print axioms CNNA.SeriesD2Tangent.inlet_limit
#check CNNA.SeriesD2Arc.halve_identity
#print axioms CNNA.SeriesD2Arc.halve_identity
#check CNNA.SeriesD2Arc.halve_gap
#print axioms CNNA.SeriesD2Arc.halve_gap
#check CNNA.SeriesD2Arc.bracket_step
#print axioms CNNA.SeriesD2Arc.bracket_step
#check CNNA.SeriesD2Arc.cauchy
#print axioms CNNA.SeriesD2Arc.cauchy
#check CNNA.SeriesD2Arc.limit_exists
#print axioms CNNA.SeriesD2Arc.limit_exists
#check CNNA.SeriesD2Arc.limit_enclosure
#print axioms CNNA.SeriesD2Arc.limit_enclosure
#check CNNA.SeriesD2Power.chord_rec
#print axioms CNNA.SeriesD2Power.chord_rec
#check CNNA.SeriesD2Power.defect_step
#print axioms CNNA.SeriesD2Power.defect_step
#check CNNA.SeriesD2Power.power_bracket
#print axioms CNNA.SeriesD2Power.power_bracket
#check CNNA.SeriesD2Mesh.fraction_limit
#print axioms CNNA.SeriesD2Mesh.fraction_limit
#check CNNA.SeriesD2Mesh.approximants_limit
#print axioms CNNA.SeriesD2Mesh.approximants_limit
#check CNNA.SeriesD2Mesh.polygon_error
#print axioms CNNA.SeriesD2Mesh.polygon_error
#check CNNA.SeriesD2Final.weighted
#print axioms CNNA.SeriesD2Final.weighted
#check CNNA.SeriesD2Final.geometric_limit
#print axioms CNNA.SeriesD2Final.geometric_limit
#check CNNA.SeriesD2Final.attained_limit
#print axioms CNNA.SeriesD2Final.attained_limit
#check CNNA.SeriesD2ArcCost.scale_identity
#print axioms CNNA.SeriesD2ArcCost.scale_identity
#check CNNA.SeriesD2ArcCost.cost_limit
#print axioms CNNA.SeriesD2ArcCost.cost_limit
#check CNNA.SeriesD2ArcCost.dyadic_cost
#print axioms CNNA.SeriesD2ArcCost.dyadic_cost
#check CNNA.SeriesD2ArcCost.inlet
#print axioms CNNA.SeriesD2ArcCost.inlet
