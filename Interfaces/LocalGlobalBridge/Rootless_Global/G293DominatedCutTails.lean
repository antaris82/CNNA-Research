import Rootless_Global.G208PrimitiveCutTailDensity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaDominatedTailModulus (μ : TreeN → TreeN) (B : QStar) (k : TreeN) : TreeN :=
  μ (k + TOField.archBound B)

theorem omegaPrimitiveExteriorCost_le_scaled
    (U V : OmegaNode TreeN.zero → QStar) (B : QStar)
    (h : ∀ e, omegaEdgeCost TreeN.zero U e ≤ B * omegaEdgeCost TreeN.zero V e)
    (A : List (OmegaOrientedEdge TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) :
    omegaPrimitiveExteriorCost U A e ≤ B * omegaPrimitiveExteriorCost V A e := by
  unfold omegaPrimitiveExteriorCost
  cases hm : memB e A with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact h e
  | true =>
    simp only [ite_true, mul_zero]
    exact le_refl _

theorem omegaPrimitiveCutTailMod_dominated
    (U V : OmegaNode TreeN.zero → QStar)
    (cuts : TreeN → List (OmegaOrientedEdge TreeN.zero))
    (μ : TreeN → TreeN) (hμ : OmegaPrimitiveCutTailMod V cuts μ)
    (B : QStar) (hBn : 𝟘 ≤ B)
    (h : ∀ e, omegaEdgeCost TreeN.zero U e ≤ B * omegaEdgeCost TreeN.zero V e) :
    OmegaPrimitiveCutTailMod U cuts (omegaDominatedTailModulus μ B) := by
  intro k F hF
  let j := TOField.archBound B
  let A := cuts (μ (k + j))
  have hsum : sumL F (omegaPrimitiveExteriorCost U A) ≤
      B * sumL F (omegaPrimitiveExteriorCost V A) := by
    have hs := sumL_le (l := F)
      (f := omegaPrimitiveExteriorCost U A)
      (g := fun e => B * omegaPrimitiveExteriorCost V A e)
      (fun e _ => omegaPrimitiveExteriorCost_le_scaled U V B h A e)
    rw [sumL_mul_left] at hs
    exact hs
  have htail : sumL F (omegaPrimitiveExteriorCost V A) ≤ eps (K := QStar) (k + j) :=
    hμ (k + j) F hF
  have hB : B ≤ natCast (K := QStar) (twoPow j) :=
    le_trans (TOField.le_archBound B) (TOField.natCast_le (TreeN.le_of_lt (lt_twoPow j)))
  have hscaled : B * sumL F (omegaPrimitiveExteriorCost V A) ≤ eps (K := QStar) k := by
    have ht := mul_le_mul_of_nonneg_left hBn htail
    have hm := mul_le_mul_of_nonneg_right (eps_nonneg (K := QStar) (k + j)) hB
    have hb := le_trans ht hm
    rw [TOField.natCast_twoPow_mul_eps_add] at hb
    exact hb
  exact le_trans hsum hscaled

end Rootless
end LocalStar
