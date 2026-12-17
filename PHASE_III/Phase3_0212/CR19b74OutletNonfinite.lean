import Phase3_0212.CR19b74Algebra
import Phase3_0212.CR19b74LateralNonfinite
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/c4f65dd8ec6c4b23bd53700c4919ba74/OutletNonfinite.lean, body verbatim, candidate-module imports renamed; integrated as native module Phase3_0212.CR19b74OutletNonfinite.

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => r181ResponseEval

private def cl104InverseCellCutExpr (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (b : TreeN) : R181ResponseExpr :=
  .product
    (cl104CellCutExpr p g.node g.arity k g.out o o 𝟘 𝟙)
    (cl104CellCutExpr p g.node g.arity k g.out o o
      (ffFoilAdjacentCoord b).2 (-(ffFoilAdjacentCoord b).1))

private theorem cl104_cell_right_inverse_cut_expr (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (hko : k.idx ≠ g.out.idx) (b : TreeN) (x : H p) :
    ewBridgeOutletCell p g k b (E p (cl104InverseCellCutExpr p g k b) x) = x := by
  unfold ewBridgeOutletCell cl104InverseCellCutExpr
  simp only [r181ResponseEval,cl104_cell_cut_expr_eval]
  rw [cl104_cell_involutive p g k hko _ _ cl104_zero_one_norm,
    cl104_cell_involutive p g k hko _ _ (cl104_coord_norm b)]

theorem cl104_outlet_not_cut_expr (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (hko : k.idx ≠ g.out.idx) (b : TreeN)
    (T : R181ResponseExpr) : ewBridgeOutletStep p g k b ≠ E p T := by
  intro h
  apply cl104_lateral_not_cut_expr p g false (.product T (cl104InverseCellCutExpr p g k b))
  funext x
  have hx := congrFun h (E p (cl104InverseCellCutExpr p g k b) x)
  rw [ewBridgeOutletStep,cl104_cell_right_inverse_cut_expr p g k hko] at hx
  exact hx

theorem cl104_outlet_inverse_not_cut_expr (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (hko : k.idx ≠ g.out.idx) (b : TreeN)
    (T : R181ResponseExpr) : ewBridgeOutletInv p g k b ≠ E p T := by
  intro h
  apply cl104_lateral_not_cut_expr p g true (.product (cl104OutletCellCutExpr p g k b) T)
  funext x
  change ffLateralLimit p g true x = E p (cl104OutletCellCutExpr p g k b) (E p T x)
  rw [← h,cl104_outlet_cell_cut_expr_eval,ewBridgeOutletCell,ewBridgeOutletInv,
    cl104_cell_involutive p g k hko _ _ cl104_zero_one_norm,
    cl104_cell_involutive p g k hko _ _ (cl104_coord_norm b)]

theorem cl104_three_child_outlet_not_primitive_word (p : N) (b : TreeN) (w : List OmegaHaarAnchorIndex) :
    ewBridgeOutletStep p cl104WitnessSite cl104WitnessChild b ≠ p3psWord p w := by
  intro h
  apply cl104_outlet_not_cut_expr p cl104WitnessSite cl104WitnessChild cl104_witness_separate.1 b
    (p3dkPrimitiveWordExpr (p3dnReverseWord w))
  funext x
  exact (congrFun h x).trans (p3ps_word_existing p w x)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cl104_outlet_not_cut_expr
#print axioms LocalStar.Rootless.cl104_outlet_inverse_not_cut_expr
#print axioms LocalStar.Rootless.cl104_three_child_outlet_not_primitive_word
