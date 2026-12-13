import Phase3_0112.GeneratedWord
import Phase3_0102.FixedArityDynamics

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "ev" => r181ResponseEval g


theorem p3dk_fixed_arity_echo_trivial (b : TreeN) (X Y : R181ResponseExpr)
    (hxr : r185RegionExpr (p3czArityRegion b) X) (hyr : r185RegionExpr (p3czArityRegion b) Y)
    (hx : R165SelfAdjoint g (ev X)) (ix : ∀ u : H, ev X (ev X u) = ev X u)
    (hy : R165SelfAdjoint g (ev Y)) (iy : ∀ u : H, ev Y (ev Y u) = ev Y u) (u : H) :
    ev (p3djGeneratedEchoExpr X Y) u = u := by
  have rx : r185RegionExpr (p3czArityRegion b) (p3djGeneratedReflectionExpr X) := ⟨hxr, trivial⟩
  have ry : r185RegionExpr (p3czArityRegion b) (p3djGeneratedReflectionExpr Y) := ⟨hyr, trivial⟩
  have hc := p3cz_arity_expr_commute g b _ _ rx ry
  have invx : ∀ v : H, ev (p3djGeneratedReflectionExpr X) (ev (p3djGeneratedReflectionExpr X) v) = v := by
    intro v
    rw [p3dj_generated_reflection_eval, p3dj_generated_reflection_eval]
    exact r177Reflection_involution g (ev X) hx ix v
  have invy : ∀ v : H, ev (p3djGeneratedReflectionExpr Y) (ev (p3djGeneratedReflectionExpr Y) v) = v := by
    intro v
    rw [p3dj_generated_reflection_eval, p3dj_generated_reflection_eval]
    exact r177Reflection_involution g (ev Y) hy iy v
  change ev (p3djGeneratedReflectionExpr X) (ev (p3djGeneratedReflectionExpr Y)
    (ev (p3djGeneratedReflectionExpr X) (ev (p3djGeneratedReflectionExpr Y) u))) = u
  rw [← hc (ev (p3djGeneratedReflectionExpr Y) u), invx, invy]

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dk_fixed_arity_echo_trivial

namespace LocalStar.Rootless
open Energy

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "ev" => r181ResponseEval g

def p3dkPrimitiveWordExpr : List OmegaHaarAnchorIndex → R181ResponseExpr
  | [] => .unit
  | a :: w => .product (r186ReflectionExpr a) (p3dkPrimitiveWordExpr w)

theorem p3dk_primitive_word_local (R : R185Region) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, ListOps.InL a w → R a) : r185RegionExpr R (p3dkPrimitiveWordExpr w) := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    exact ⟨r186ReflectionExpr_local R a (hw a (Or.inl rfl)), ih (fun b hb => hw b (Or.inr hb))⟩

theorem p3dk_primitive_word_pair (w : List OmegaHaarAnchorIndex) (u v : H) :
    omegaHaarCompletion_pair g (ev (p3dkPrimitiveWordExpr w) u) (ev (p3dkPrimitiveWordExpr w) v) =
      omegaHaarCompletion_pair g u v := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change omegaHaarCompletion_pair g
      (ev (r186ReflectionExpr a) (ev (p3dkPrimitiveWordExpr w) u))
      (ev (r186ReflectionExpr a) (ev (p3dkPrimitiveWordExpr w) v)) = _
    rw [r186ReflectionExpr_eval,r186ReflectionExpr_eval,omegaHaarCompletion_reflection_pair,ih]

theorem p3dk_fixed_arity_word_involution (b : TreeN) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, ListOps.InL a w → p3czArityRegion b a) (u : H) :
    ev (p3dkPrimitiveWordExpr w) (ev (p3dkPrimitiveWordExpr w) u) = u := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
    have ha := r186ReflectionExpr_local (p3czArityRegion b) a (hw a (Or.inl rfl))
    have ht : ∀ d, ListOps.InL d w → p3czArityRegion b d := fun d hd => hw d (Or.inr hd)
    have hb := p3dk_primitive_word_local (p3czArityRegion b) w ht
    have hc := p3cz_arity_expr_commute g b (r186ReflectionExpr a) (p3dkPrimitiveWordExpr w) ha hb
    change ev (r186ReflectionExpr a) (ev (p3dkPrimitiveWordExpr w)
      (ev (r186ReflectionExpr a) (ev (p3dkPrimitiveWordExpr w) u))) = u
    rw [← hc (ev (p3dkPrimitiveWordExpr w) u),ih ht u,r186ReflectionExpr_eval,
      r186ReflectionExpr_eval,omegaHaarCompletion_reflection_involution]

theorem p3dk_fixed_arity_word_commute (b : TreeN) (w v : List OmegaHaarAnchorIndex)
    (hw : ∀ a, ListOps.InL a w → p3czArityRegion b a)
    (hv : ∀ a, ListOps.InL a v → p3czArityRegion b a) (u : H) :
    ev (p3dkPrimitiveWordExpr w) (ev (p3dkPrimitiveWordExpr v) u) =
      ev (p3dkPrimitiveWordExpr v) (ev (p3dkPrimitiveWordExpr w) u) :=
  p3cz_arity_expr_commute g b _ _ (p3dk_primitive_word_local _ w hw)
    (p3dk_primitive_word_local _ v hv) u

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dkPrimitiveWordExpr
#print axioms LocalStar.Rootless.p3dk_primitive_word_local
#print axioms LocalStar.Rootless.p3dk_primitive_word_pair
#print axioms LocalStar.Rootless.p3dk_fixed_arity_word_involution
#print axioms LocalStar.Rootless.p3dk_fixed_arity_word_commute
