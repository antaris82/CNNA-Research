import Rootless_Global.G593HaarFiniteEdgeProjection

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r164ShellNormal (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (s : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) : OmegaHaarNamedEnergyCompletion p := r164EdgeSum p F s

def r164ShellProjection (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (s : (OmegaOrientedEdge TreeN.zero) → TreeR QStar)
    (t : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_difference p (r164EdgeProjection p F U)
    (omegaHaarCompletion_scale p (t * omegaHaarCompletion_pair p U (r164ShellNormal p F s)) (r164ShellNormal p F s))

theorem r164ShellNormal_sq (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (s : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) :
    omegaHaarCompletion_pair p (r164ShellNormal p F s) (r164ShellNormal p F s) = SComplex.sumRL F (fun e => s e * s e) := by
  unfold r164ShellNormal
  rw [r164EdgeSum_pair_right]
  exact SComplex.sumRL_congr F (fun e he => congrArg (fun a => s e * a) (r164EdgeSum_coord_in p F hF s e he))

theorem r164ShellProjection_selfAdjoint (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (s : (OmegaOrientedEdge TreeN.zero) → TreeR QStar)
    (t : TreeR QStar) (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r164ShellProjection p F s t U) V = omegaHaarCompletion_pair p U (r164ShellProjection p F s t V) := by
  unfold r164ShellProjection
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    r164EdgeProjection_selfAdjoint,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm p (r164ShellNormal p F s) V]
  rw [mul_assoc,mul_comm (omegaHaarCompletion_pair p U (r164ShellNormal p F s)) (omegaHaarCompletion_pair p V (r164ShellNormal p F s)),← mul_assoc]

theorem r164ShellProjection_coord_in (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (s : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) (t : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (e : OmegaOrientedEdge TreeN.zero) (he : InL e F) :
    r164EdgeCoord p (r164ShellProjection p F s t U) e =
      r164EdgeCoord p U e + -((t * omegaHaarCompletion_pair p U (r164ShellNormal p F s)) * s e) := by
  unfold r164EdgeCoord r164ShellProjection
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left]
  change r164EdgeCoord p (r164EdgeProjection p F U) e + -((t * omegaHaarCompletion_pair p U (r164ShellNormal p F s)) * r164EdgeCoord p (r164ShellNormal p F s) e) = _
  rw [show r164EdgeCoord p (r164EdgeProjection p F U) e = r164EdgeCoord p U e from r164EdgeSum_coord_in p F hF _ e he,
    show r164EdgeCoord p (r164ShellNormal p F s) e = s e from r164EdgeSum_coord_in p F hF s e he]
  rfl

theorem r164ShellProjection_coord_out (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (s : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) (t : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e F) :
    r164EdgeCoord p (r164ShellProjection p F s t U) e = 𝟘 := by
  unfold r164EdgeCoord r164ShellProjection
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left]
  change r164EdgeCoord p (r164EdgeProjection p F U) e + -((t * omegaHaarCompletion_pair p U (r164ShellNormal p F s)) * r164EdgeCoord p (r164ShellNormal p F s) e) = 𝟘
  rw [show r164EdgeCoord p (r164EdgeProjection p F U) e = 𝟘 from r164EdgeSum_coord_out p F hF _ e he,
    show r164EdgeCoord p (r164ShellNormal p F s) e = 𝟘 from r164EdgeSum_coord_out p F hF _ e he,mul_zero,neg_zero,add_zero]

theorem r164ShellProjection_normal (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (s : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) (t : TreeR QStar)
    (ht : t * SComplex.sumRL F (fun e => s e * s e) = 𝟙) :
    r164ShellProjection p F s t (r164ShellNormal p F s) = omegaHaarCompletion_zero p := by
  unfold r164ShellProjection
  rw [r164ShellNormal_sq p F hF,ht,omegaHaarCompletion_scale_one]
  have h : r164EdgeProjection p F (r164ShellNormal p F s) = r164ShellNormal p F s := by
    unfold r164EdgeProjection r164ShellNormal
    apply r164EdgeSum_congr
    intro e he
    exact r164EdgeSum_coord_in p F hF s e he
  rw [h]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem r164ShellProjection_balance (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (s : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) (t : TreeR QStar)
    (ht : t * SComplex.sumRL F (fun e => s e * s e) = 𝟙) (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r164ShellProjection p F s t U) (r164ShellNormal p F s) = 𝟘 := by
  rw [r164ShellProjection_selfAdjoint,r164ShellProjection_normal p F hF s t ht,omegaHaarCompletion_pair_zero_right]

theorem r164ShellProjection_edgeProjection_fixed (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (s : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) (t : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :
    r164EdgeProjection p F (r164ShellProjection p F s t U) = r164ShellProjection p F s t U := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← r164EdgeProjection_selfAdjoint p F C]
  unfold r164ShellProjection
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    ← r164EdgeProjection_selfAdjoint p F (r164EdgeProjection p F C) U,r164EdgeProjection_idem p F hF C]
  have h : r164EdgeProjection p F (r164ShellNormal p F s) = r164ShellNormal p F s := by
    unfold r164EdgeProjection r164ShellNormal
    apply r164EdgeSum_congr
    intro e he
    exact r164EdgeSum_coord_in p F hF s e he
  rw [r164EdgeProjection_selfAdjoint p F C U,r164EdgeProjection_selfAdjoint p F C (r164ShellNormal p F s),h]

theorem r164ShellProjection_idem (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (s : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) (t : TreeR QStar)
    (ht : t * SComplex.sumRL F (fun e => s e * s e) = 𝟙) (U : OmegaHaarNamedEnergyCompletion p) :
    r164ShellProjection p F s t (r164ShellProjection p F s t U) = r164ShellProjection p F s t U := by
  change omegaHaarCompletion_difference p (r164EdgeProjection p F (r164ShellProjection p F s t U))
    (omegaHaarCompletion_scale p (t * omegaHaarCompletion_pair p (r164ShellProjection p F s t U) (r164ShellNormal p F s)) (r164ShellNormal p F s)) = _
  rw [r164ShellProjection_edgeProjection_fixed p F hF,r164ShellProjection_balance p F hF s t ht,mul_zero,omegaHaarCompletion_scale_zero]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem r164ShellProjection_fixed_iff (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (s : OmegaOrientedEdge TreeN.zero → TreeR QStar) (t : TreeR QStar)
    (ht : t * SComplex.sumRL F (fun e => s e * s e) = 𝟙) (U : OmegaHaarNamedEnergyCompletion p) :
    r164ShellProjection p F s t U = U ↔
      (∀ e, ¬ InL e F → r164EdgeCoord p U e = 𝟘) ∧
      SComplex.sumRL F (fun e => s e * r164EdgeCoord p U e) = 𝟘 := by
  constructor
  · intro h
    constructor
    · intro e he
      rw [← h]
      exact r164ShellProjection_coord_out p F hF s t U e he
    · have hb := r164ShellProjection_balance p F hF s t ht U
      rw [h] at hb
      unfold r164ShellNormal at hb
      rw [r164EdgeSum_pair_right] at hb
      exact hb
  · intro h
    have hb : omegaHaarCompletion_pair p U (r164ShellNormal p F s) = 𝟘 := by
      unfold r164ShellNormal
      rw [r164EdgeSum_pair_right]
      exact h.2
    unfold r164ShellProjection
    rw [(r164EdgeProjection_fixed_iff p F hF U).mpr h.1,hb,mul_zero,omegaHaarCompletion_scale_zero]
    apply omegaHaarCompletion_pair_ext p
    intro C
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

end Rootless
end LocalStar
