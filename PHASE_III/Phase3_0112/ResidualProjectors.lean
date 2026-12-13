import Phase3_0112.ResidualCells
import Rootless_Global.G659HaarTwistedLieBridge

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "S" => omegaHaarCompletion_scale g
local notation "ev" => r181ResponseEval g

theorem p3dj_rank_idem (X : R181ResponseExpr) (x : H) (k : TreeR QStar)
    (hx : ∀ y, ev X y = S (k * B x y) x) (hf : ev X x = x) (y : H) :
    ev X (ev X y) = ev X y := by
  calc
    ev X (ev X y) = ev X (S (k * B x y) x) := congrArg (ev X) (hx y)
    _ = S (k * B x y) (ev X x) := r181ResponseEval_scale g X _ x
    _ = ev X y := by rw [hf, ← hx y]

theorem p3dj_rank_selfAdjoint (X : R181ResponseExpr) (x : H) (k : TreeR QStar)
    (hx : ∀ y, ev X y = S (k * B x y) x) :
    R165SelfAdjoint g (ev X) := by
  intro u v
  rw [hx u,hx v,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm g u x,mul_right_comm]

theorem p3dj_residual_proj_idem (b d : TreeN) (h : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (y : H) :
    ev (cnna111ResidualProjExpr g b d c) (ev (cnna111ResidualProjExpr g b d c) y) =
      ev (cnna111ResidualProjExpr g b d c) y := by
  exact p3dj_rank_idem g _ _ _
    (cnna111_residual_proj_actual g b d (TreeN.le_of_lt h) c)
    (cnna111_residual_proj_fixes g b d h c) y

theorem p3dj_residual_proj_selfAdjoint (b d : TreeN) (h : TreeN.PathLE b d)
    (c : Child (r248Arity b)) : R165SelfAdjoint g (ev (cnna111ResidualProjExpr g b d c)) := by
  exact p3dj_rank_selfAdjoint g _ _ _ (cnna111_residual_proj_actual g b d h c)

theorem p3dj_residual_reflection_involutive (b d : TreeN) (h : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (y : H) :
    r165ProjectorReflection g (ev (cnna111ResidualProjExpr g b d c))
      (r165ProjectorReflection g (ev (cnna111ResidualProjExpr g b d c)) y) = y :=
  r177Reflection_involution g _ (p3dj_residual_proj_selfAdjoint g b d (TreeN.le_of_lt h) c)
    (p3dj_residual_proj_idem g b d h c) y

theorem p3dj_residual_reflection_pair (b d : TreeN) (h : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (u v : H) :
    B (r165ProjectorReflection g (ev (cnna111ResidualProjExpr g b d c)) u)
      (r165ProjectorReflection g (ev (cnna111ResidualProjExpr g b d c)) v) = B u v := by
  have hs := r177Reflection_selfAdjoint g _ (p3dj_residual_proj_selfAdjoint g b d (TreeN.le_of_lt h) c)
  rw [hs u (r165ProjectorReflection g (ev (cnna111ResidualProjExpr g b d c)) v),
    p3dj_residual_reflection_involutive g b d h c]

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dj_rank_idem
#print axioms LocalStar.Rootless.p3dj_rank_selfAdjoint
#print axioms LocalStar.Rootless.p3dj_residual_proj_idem
#print axioms LocalStar.Rootless.p3dj_residual_proj_selfAdjoint
#print axioms LocalStar.Rootless.p3dj_residual_reflection_involutive
#print axioms LocalStar.Rootless.p3dj_residual_reflection_pair
