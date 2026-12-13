import Rootless_Global.G390EnergySupremumAddition

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def OmegaRealTailTight (U : OmegaNode TreeN.zero → TreeR QStar) : Prop :=
  ∀ k : TreeN, ∃ A : List (OmegaOrientedEdge TreeN.zero),
    NodupL A ∧ OmegaRealPrimitiveExteriorBound U A (eps k)

theorem omegaRealExteriorCost_nonneg (U : OmegaNode TreeN.zero → TreeR QStar)
    (A : List (OmegaOrientedEdge TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) :
    𝟘 ≤ omegaRealPrimitiveExteriorCost U A e := by
  unfold omegaRealPrimitiveExteriorCost
  cases h : memB e A with
  | true => exact TreeR.le_refl _
  | false => exact omegaReal_square_nonneg (omegaRealEdgeDrop U e)

theorem omegaRealExteriorCost_cover_le (U : OmegaNode TreeN.zero → TreeR QStar)
    (A B : List (OmegaOrientedEdge TreeN.zero))
    (hAB : ∀ e, InL e A → InL e B) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealPrimitiveExteriorCost U B e ≤ omegaRealPrimitiveExteriorCost U A e := by
  unfold omegaRealPrimitiveExteriorCost
  cases hB : memB e B with
  | true =>
    cases hA : memB e A with
    | true => exact TreeR.le_refl _
    | false => exact omegaReal_square_nonneg (omegaRealEdgeDrop U e)
  | false =>
    have hA : memB e A = false := (memB_false_iff e A).mpr
      (fun h => ((memB_false_iff e B).mp hB) (hAB e h))
    rw [hA]
    exact TreeR.le_refl _

theorem omegaRealExteriorBound_cover (U : OmegaNode TreeN.zero → TreeR QStar)
    (A B : List (OmegaOrientedEdge TreeN.zero)) (hAB : ∀ e, InL e A → InL e B)
    (r : QStar) (hA : OmegaRealPrimitiveExteriorBound U A r) :
    OmegaRealPrimitiveExteriorBound U B r := by
  intro F hF
  exact TreeR.le_trans (SComplex.sumRL_le F (fun e _ => omegaRealExteriorCost_cover_le U A B hAB e)) (hA F hF)

theorem omegaRealExteriorBound_neg (U : OmegaNode TreeN.zero → TreeR QStar)
    (A : List (OmegaOrientedEdge TreeN.zero)) (r : QStar)
    (h : OmegaRealPrimitiveExteriorBound U A r) :
    OmegaRealPrimitiveExteriorBound (fun v => -U v) A r := by
  intro F hF
  have he : SComplex.sumRL F (omegaRealPrimitiveExteriorCost (fun v => -U v) A) =
      SComplex.sumRL F (omegaRealPrimitiveExteriorCost U A) := by
    apply SComplex.sumRL_congr F
    intro e _
    unfold omegaRealPrimitiveExteriorCost
    cases hA : memB e A with
    | true => rfl
    | false =>
      unfold omegaRealEdgeCost
      rw [omegaRealEdgeDrop_neg, neg_mul_neg]
  rw [he]
  exact h F hF

theorem omegaRealExterior_sum_triangle (U V : OmegaNode TreeN.zero → TreeR QStar)
    (A F : List (OmegaOrientedEdge TreeN.zero)) :
    SComplex.sumRL F (omegaRealPrimitiveExteriorCost (fun v => U v + V v) A) ≤
      omegaRealTwo * SComplex.sumRL F (omegaRealPrimitiveExteriorCost U A) +
      omegaRealTwo * SComplex.sumRL F (omegaRealPrimitiveExteriorCost V A) := by
  have h := SComplex.sumRL_le (f := omegaRealPrimitiveExteriorCost (fun v => U v + V v) A)
    (g := fun e => omegaRealTwo * omegaRealPrimitiveExteriorCost U A e +
      omegaRealTwo * omegaRealPrimitiveExteriorCost V A e) F (by
      intro e _
      unfold omegaRealPrimitiveExteriorCost
      cases he : memB e A with
      | true =>
        change (𝟘 : TreeR QStar) ≤ omegaRealTwo * 𝟘 + omegaRealTwo * 𝟘
        simp only [mul_zero, add_zero]
        exact TreeR.le_refl _
      | false =>
        unfold omegaRealEdgeCost
        rw [omegaRealEdgeDrop_add]
        exact omegaReal_square_triangle _ _)
  rw [SComplex.sumRL_add, SComplex.sumRL_mul_left, SComplex.sumRL_mul_left] at h
  exact h

theorem omegaRealTailTight_add (U V : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealTailTight U) (hV : OmegaRealTailTight V) :
    OmegaRealTailTight (fun v => U v + V v) := by
  intro k
  let j := TreeN.succ (TreeN.succ k)
  obtain ⟨A,hA,hUA⟩ := hU j
  obtain ⟨B,hB,hVB⟩ := hV j
  let C := FTree.dedupL (appL A B)
  have hAC : ∀ e, InL e A → InL e C := fun e he =>
    (FTree.mem_dedupL _ e).mpr (inL_appL_left B he)
  have hBC : ∀ e, InL e B → InL e C := fun e he =>
    (FTree.mem_dedupL _ e).mpr (inL_appL_right A he)
  refine ⟨C, FTree.nodup_dedupL _, ?_⟩
  intro F hF
  have ha := omegaRealExteriorBound_cover U A C hAC (eps j) hUA F hF
  have hb := omegaRealExteriorBound_cover V B C hBC (eps j) hVB F hF
  have ht := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg ha)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hb)
  change _ ≤ omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) +
    omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) at ht
  rw [omegaRealFourEps_shift k] at ht
  exact TreeR.le_trans (omegaRealExterior_sum_triangle U V C F) ht

theorem omegaRealTailTight_neg (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealTailTight U) : OmegaRealTailTight (fun v => -U v) := by
  intro k
  obtain ⟨A,hA,h⟩ := hU k
  exact ⟨A,hA,omegaRealExteriorBound_neg U A (eps k) h⟩

theorem omegaRealTailTight_add_iff (U V : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealTailTight U) :
    OmegaRealTailTight (fun v => U v + V v) ↔ OmegaRealTailTight V := by
  constructor
  · intro h
    have ht := omegaRealTailTight_add (fun v => -U v) (fun v => U v + V v)
      (omegaRealTailTight_neg U hU) h
    have he : (fun v => -U v + (U v + V v)) = V := by
      funext v
      rw [← add_assoc, neg_add_cancel, zero_add]
    rw [he] at ht
    exact ht
  · exact omegaRealTailTight_add U V hU

end Rootless
end LocalStar
