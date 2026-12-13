import Rootless_Global.G685HaarGeneratedResponseAlgebra

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def R181SectorCommutant (p : OmegaNode TreeN.zero) (T : R165Endo p) : Prop :=
  ∀ a U, T (omegaHaarCompletion_reminimize p a U) = omegaHaarCompletion_reminimize p a (T U)

theorem r181SectorCommutant_expr (p : OmegaNode TreeN.zero) (T : R165Endo p)
    (hT : R181SectorCommutant p T)
    (ha : ∀ U V, T (omegaHaarCompletion_add p U V) = omegaHaarCompletion_add p (T U) (T V))
    (hs : ∀ r U, T (omegaHaarCompletion_scale p r U) = omegaHaarCompletion_scale p r (T U))
    (X : R181ResponseExpr) : ∀ U, T (r181ResponseEval p X U) = r181ResponseEval p X (T U) := by
  induction X with
  | unit => intro U; rfl
  | sector a => exact hT a
  | sum X Y hx hy =>
    intro U
    change T (omegaHaarCompletion_add p (r181ResponseEval p X U) (r181ResponseEval p Y U)) =
      omegaHaarCompletion_add p (r181ResponseEval p X (T U)) (r181ResponseEval p Y (T U))
    rw [ha,hx,hy]
  | scale r X hx =>
    intro U
    change T (omegaHaarCompletion_scale p r (r181ResponseEval p X U)) =
      omegaHaarCompletion_scale p r (r181ResponseEval p X (T U))
    rw [hs,hx]
  | product X Y hx hy =>
    intro U
    change T (r181ResponseEval p X (r181ResponseEval p Y U)) = r181ResponseEval p X (r181ResponseEval p Y (T U))
    rw [hx,hy]

theorem r181SectorCommutant_iff (p : OmegaNode TreeN.zero) (X : R181ResponseExpr) :
    R181SectorCommutant p (r181ResponseEval p X) ↔
      ∀ Y U, r181ResponseEval p X (r181ResponseEval p Y U) = r181ResponseEval p Y (r181ResponseEval p X U) := by
  constructor
  · intro h Y
    exact r181SectorCommutant_expr p _ h (r181ResponseEval_add p X) (r181ResponseEval_scale p X) Y
  · intro h a U
    exact h (.sector a) U

theorem r181SectorCommutant_star (p : OmegaNode TreeN.zero) (X : R181ResponseExpr)
    (h : R181SectorCommutant p (r181ResponseEval p X)) :
    R181SectorCommutant p (r181ResponseEval p (r181ResponseStar X)) := by
  intro a U
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← r181ResponseStar_pair p X C (omegaHaarCompletion_reminimize p a U),
    ← omegaHaarCompletion_reminimize_selfAdjoint p a (r181ResponseEval p X C) U,
    ← omegaHaarCompletion_reminimize_selfAdjoint p a C (r181ResponseEval p (r181ResponseStar X) U),
    ← r181ResponseStar_pair p X (omegaHaarCompletion_reminimize p a C) U,h a C]

theorem r181SectorCommutant_has_nonmember (p : OmegaNode TreeN.zero) :
    ∃ a : OmegaHaarAnchorIndex, ¬ R181SectorCommutant p (omegaHaarCompletion_reminimize p a) := by
  obtain ⟨a,b,U,h⟩ := omegaHaarCompletion_has_noncommuting_sectors p
  refine ⟨a,?_⟩
  intro he
  apply h
  unfold omegaHaarCompletion_commutator
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr (he b U)

end Rootless
end LocalStar
