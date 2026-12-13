import Rootless_Global.G224PrimitiveCutProjectors

open CSR CRing TField TOField ListOps
namespace LocalStar
namespace Rootless

def advCount (F : List (OmegaOrientedEdge TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) : QStar :=
  sumL F (fun f => if f = e then 𝟙 else 𝟘)

theorem adv_term (f e : OmegaOrientedEdge TreeN.zero) (U : OmegaNode TreeN.zero → QStar) :
    omegaEdgeDrop TreeN.zero
      (omegaPrimitiveCutPotential f.1 f.2 𝟘 (-omegaEdgeDrop TreeN.zero U f)) e =
      (if f = e then 𝟙 else 𝟘) * omegaEdgeDrop TreeN.zero U e := by
  by_cases h : f = e
  · subst h
    rw [ite_eq_left rfl, one_mul]
    obtain ⟨v, c⟩ := f
    rw [omegaPrimitiveCutPotential_drop, zero_add, neg_neg]
  · rw [ite_eq_right h, zero_mul]
    exact omegaPrimitiveCutPotential_noExterior f.1 f.2 _ _ e (fun h' => h h'.symm)

theorem adv_trunc_drop (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaNode TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (omegaFiniteCutTruncation anchor F U) e =
      advCount F e * omegaEdgeDrop TreeN.zero U e := by
  unfold omegaFiniteCutTruncation
  rw [omegaFiniteCutSum_drop_sum]
  unfold advCount omegaGradientCutCoordinates
  induction F with
  | nil => exact (zero_mul _).symm
  | cons f fs ih =>
      change omegaEdgeDrop TreeN.zero
          (omegaPrimitiveCutPotential f.1 f.2 𝟘 (-omegaEdgeDrop TreeN.zero U f)) e +
          sumL (mapL (fun e => (e, -omegaEdgeDrop TreeN.zero U e)) fs) _ =
        ((if f = e then 𝟙 else 𝟘) + sumL fs (fun f => if f = e then 𝟙 else 𝟘)) *
          omegaEdgeDrop TreeN.zero U e
      rw [adv_term, ih]
      exact (CSR.right_distrib _ _ _).symm

theorem adv_cutProjection_commute_noNodup (anchor : OmegaNode TreeN.zero)
    (F G : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaNode TreeN.zero → QStar) :
    omegaFiniteCutTruncation anchor F (omegaFiniteCutTruncation anchor G U) =
      omegaFiniteCutTruncation anchor G (omegaFiniteCutTruncation anchor F U) := by
  apply omegaPotential_eq_of_anchor_and_drops _ _ anchor
  · simp only [omegaFiniteCutTruncation_anchor]
  · intro e
    rw [adv_trunc_drop, adv_trunc_drop, adv_trunc_drop, adv_trunc_drop,
      ← mul_assoc, ← mul_assoc, mul_comm (advCount F e)]

end Rootless
end LocalStar
