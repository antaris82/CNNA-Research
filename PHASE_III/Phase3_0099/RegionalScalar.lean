import Rootless_Global.G714HaarVectorStatesOrbit
import Rootless_Global.G699HaarFiniteResponseCommutant

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "P" => omegaHaarCompletion_reminimize p a
local notation "S" => omegaHaarCompletion_scale p
local notation "Z" => omegaHaarCompletion_zero p
local notation "eval" => r181ResponseEval p

def p3cwOutsideScalar : R181ResponseExpr → TreeR QStar
  | .unit => 𝟙
  | .sector _ => 𝟘
  | .sum X Y => p3cwOutsideScalar X + p3cwOutsideScalar Y
  | .scale r X => r * p3cwOutsideScalar X
  | .product X Y => p3cwOutsideScalar X * p3cwOutsideScalar Y

theorem p3cw_cone_expr_outside (X : R181ResponseExpr) (hX : r185RegionExpr (r185ConeRegion a) X) (U : H) (hU : P U = Z) :
    eval X U = S (p3cwOutsideScalar X) U := by
  induction X generalizing U with
  | unit => exact (omegaHaarCompletion_scale_one p U).symm
  | sector d =>
    change omegaHaarCompletion_reminimize p d U = S 𝟘 U
    rw [← omegaHaarCompletion_reminimize_nested_down p d a hX U,hU,omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_scale_zero]
  | sum X Y hx hy =>
    change omegaHaarCompletion_add p (eval X U) (eval Y U) = S (p3cwOutsideScalar X+p3cwOutsideScalar Y) U
    rw [hx hX.1 U hU,hy hX.2 U hU,omegaHaarCompletion_scale_add_scalar]
  | scale r X hx =>
    change S r (eval X U) = S (r*p3cwOutsideScalar X) U
    rw [hx hX U hU,omegaHaarCompletion_scale_mul]
  | product X Y hx hy =>
    change eval X (eval Y U) = S (p3cwOutsideScalar X*p3cwOutsideScalar Y) U
    rw [hy hX.2 U hU,r181ResponseEval_scale,hx hX.1 U hU,omegaHaarCompletion_scale_mul,mul_comm (p3cwOutsideScalar Y)]

theorem p3cw_cone_algebra_outside (A : R181ResponseAlgebra p) (hA : r185RegionAlgebra p (r185ConeRegion a) A) :
    ∃ r : TreeR QStar, ∀ U : H, P U = Z → r181AlgebraRep p A U = S r U := by
  obtain ⟨X,hX,rfl⟩ := hA
  exact ⟨p3cwOutsideScalar X,fun U hU => p3cw_cone_expr_outside p a X hX U hU⟩

end

theorem p3cw_root_state_weight (p o : OmegaNode TreeN.zero) (b : TreeN) (i : Child (TreeN.succ (TreeN.succ b))) :
    r185VectorState p (r163EdgeUnit p (o,i.idx)) (r181AlgebraClass p (.sector ⟨o,b⟩)) =
      TreeR.ofQ ((𝟙 + -inv (natCast (TreeN.succ (TreeN.succ b)))) * (𝟙 + -inv (natCast (TreeN.succ (TreeN.succ b))))) := by
  change omegaHaarCompletion_pair p (r163EdgeUnit p (o,i.idx))
    (omegaHaarCompletion_reminimize p ⟨o,b⟩ (r163EdgeUnit p (o,i.idx))) = _
  rw [r183RootProjectorEntry,pt_self]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cwOutsideScalar
#print axioms LocalStar.Rootless.p3cw_cone_expr_outside
#print axioms LocalStar.Rootless.p3cw_cone_algebra_outside
#print axioms LocalStar.Rootless.p3cw_root_state_weight
