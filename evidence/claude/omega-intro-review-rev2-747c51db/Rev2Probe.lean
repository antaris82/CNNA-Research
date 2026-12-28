import Rootless_Global.G741LabelledDtNReconstruction
import Rootless_Global.G734GreenOverlapAndDtNInverse
import Rootless_Global.G743ScalarEnergyCompleteness
import Rootless_Global.G173ExecutableFiniteDtN
import Rootless_Global.G200GreenThreePoint
import Rootless_Global.G201CofinalTraceCompletion
import Rootless_Global.G209CofinalExactEnergy
import Rootless_Global.G223ExplicitCofinalSchedule
import TreeAnalysis.RayDecisionPrinciples
import TreeAnalysis.ApartnessStrength
import LocalStar.BarycentricChoiceRetract
import LocalStar.ZornInformation
import LocalStar.SelectionControls
import ConsolidatedR51.PinnedCompletenessNecessary
import Phase3_0190.GenesisFoilSelectionNoGo
import Phase3_0148.GenesisResponseOrder
open LocalStar LocalStar.Rootless
#check @r197DtN_agreement_iff_terminal_distances
#check @r190DtN_green_column_action
#check @omegaGreen_three_distance
#check @omegaFiniteDtNMatrix_correct
#check @omegaFiniteFreeResponse_solve_data_correct
#check @r201OneEdgeComplete_iff_scalar
#check @omegaSolvedTerminalTrackedLimit_cofinal_eq_data
#check @omegaSolvedTerminalTrackedLimit_cofinal_independent
#check @omegaSolvedCofinal_energy_limits_independent
#print Zorn.ordId
#print Zorn.ordSw
#print axioms r197DtN_agreement_iff_terminal_distances
#print axioms r190DtN_green_column_action
#print axioms omegaGreen_three_distance
#print axioms omegaFiniteDtNMatrix_correct
#print axioms omegaFiniteFreeResponse_solve_data_correct
#print axioms r201OneEdgeComplete_iff_scalar
#print axioms TreeR.inv_iff_markov
#print axioms TreeR.zeroOrApart_iff_lpo
#print axioms LocalStar.SComplex.adv_baryChoice_iff_choiceNN
#print axioms p3go_no_equivariant_point
#print axioms omegaExplicitCofinalModuli_imply_LPO
#print axioms RayDecision.ray_eq_or_ne_iff_wlpo
#print axioms RayDecision.ray_eq_or_diff_iff_lpo
#print axioms ff_foil_certified_branch_existence_iff_lpo
#print axioms r51_global_pinned_complete_requires_scalar
#print axioms r51_all_named_representable_requires_lpo
#check @Zorn.static_response_no_orientation
#print axioms Zorn.static_response_no_orientation
#print axioms Selection.selection_choices_distinct
/-- Histories are stored latest first; read backwards, `ordId` selects children 0, 1, 2, 3. -/
example : ListOps.mapL Child.idx Zorn.ordId =
    [TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)), TreeN.succ (TreeN.succ TreeN.zero), TreeN.succ TreeN.zero, TreeN.zero] := by decide
/-- `ordSw` selects 1, 0, 2, 3. -/
example : ListOps.mapL Child.idx Zorn.ordSw =
    [TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)), TreeN.succ (TreeN.succ TreeN.zero), TreeN.zero, TreeN.succ TreeN.zero] := by decide
