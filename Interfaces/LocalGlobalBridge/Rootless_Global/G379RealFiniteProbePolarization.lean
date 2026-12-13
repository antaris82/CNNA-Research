import Rootless_Global.G378RealSelectedIntrinsicClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaRealPrimitiveCross (F : List (OmegaOrientedEdge TreeN.zero))
    (U V : OmegaNode TreeN.zero → TreeR QStar) : TreeR QStar :=
  SComplex.sumRL F (fun e => omegaRealEdgeDrop U e * omegaRealEdgeDrop V e)

theorem omegaRealPrimitiveCross_ofQ (F : List (OmegaOrientedEdge TreeN.zero))
    (U V : OmegaNode TreeN.zero → QStar) :
    omegaRealPrimitiveCross F (fun x => TreeR.ofQ (U x)) (fun x => TreeR.ofQ (V x)) =
      TreeR.ofQ (omegaFiniteCrossEnergy TreeN.zero F U V) := by
  unfold omegaRealPrimitiveCross omegaFiniteCrossEnergy
  rw [← SComplex.sumRL_ofQ (fun e => omegaEdgeDrop TreeN.zero U e * omegaEdgeDrop TreeN.zero V e) F]
  apply SComplex.sumRL_congr F
  intro e _
  rw [omegaRealEdgeDrop_ofQ, omegaRealEdgeDrop_ofQ, TreeR.ofQ_mul]

theorem omegaRealPrimitiveCross_add_right (F : List (OmegaOrientedEdge TreeN.zero))
    (U V W : OmegaNode TreeN.zero → TreeR QStar) :
    omegaRealPrimitiveCross F U (fun x => V x + W x) =
      omegaRealPrimitiveCross F U V + omegaRealPrimitiveCross F U W := by
  unfold omegaRealPrimitiveCross
  have h : SComplex.sumRL F (fun e => omegaRealEdgeDrop U e *
      omegaRealEdgeDrop (fun x => V x + W x) e) =
      SComplex.sumRL F (fun e => omegaRealEdgeDrop U e * omegaRealEdgeDrop V e +
        omegaRealEdgeDrop U e * omegaRealEdgeDrop W e) := by
    apply SComplex.sumRL_congr F
    intro e _
    rw [omegaRealEdgeDrop_add, left_distrib]
  rw [h, SComplex.sumRL_add]

theorem omegaRealEnergyOn_polarize (F : List (OmegaOrientedEdge TreeN.zero))
    (U V : OmegaNode TreeN.zero → TreeR QStar) :
    omegaRealEnergyOn (fun x => U x + V x) F =
      omegaRealEnergyOn U F + omegaRealEnergyOn V F +
        omegaRealTwo * omegaRealPrimitiveCross F U V := by
  unfold omegaRealEnergyOn omegaRealPrimitiveCross
  have h : SComplex.sumRL F (omegaRealEdgeCost (fun x => U x + V x)) =
      SComplex.sumRL F (fun e => omegaRealEdgeCost U e + omegaRealEdgeCost V e +
        omegaRealTwo * (omegaRealEdgeDrop U e * omegaRealEdgeDrop V e)) := by
    apply SComplex.sumRL_congr F
    intro e _
    unfold omegaRealEdgeCost omegaRealTwo
    rw [omegaRealEdgeDrop_add, add_mul_self, add_right_comm]
  rw [h, SComplex.sumRL_add, SComplex.sumRL_add, SComplex.sumRL_mul_left]

theorem omegaRealYoung_lower (r s a d : TreeR QStar) (hr : 𝟘 ≤ r)
    (hrs : r * s = 𝟙) :
    𝟘 ≤ r * (a * a) + s * (d * d) + omegaRealTwo * (a * d) := by
  have h := TreeR.mul_le_mul_of_nonneg_left hr (omegaReal_square_nonneg (a + s * d))
  rw [mul_zero] at h
  have h1 : r * ((s * d) * (s * d)) = s * (d * d) := by
    rw [mul_mul_mul_comm, mul_assoc s s (d * d), ← mul_assoc r s (s * (d * d)), hrs, one_mul]
  have h2 : r * ((𝟙 + 𝟙) * (a * (s * d))) = omegaRealTwo * (a * d) := by
    unfold omegaRealTwo
    calc
      r * ((𝟙 + 𝟙) * (a * (s * d))) = (𝟙 + 𝟙) * ((r * s) * (a * d)) := by
        simp only [mul_comm, mul_left_comm]
      _ = _ := by rw [hrs, one_mul]
  rw [add_mul_self, left_distrib, left_distrib, h1, h2, add_right_comm] at h
  exact h

theorem omegaRealPrimitiveCross_lower_budget (F : List (OmegaOrientedEdge TreeN.zero))
    (U D : OmegaNode TreeN.zero → TreeR QStar) (r s : TreeR QStar)
    (hr : 𝟘 ≤ r) (hrs : r * s = 𝟙) :
    𝟘 ≤ r * omegaRealEnergyOn U F + s * omegaRealEnergyOn D F +
      omegaRealTwo * omegaRealPrimitiveCross F U D := by
  have h : 𝟘 ≤ SComplex.sumRL F (fun e => r * omegaRealEdgeCost U e +
      s * omegaRealEdgeCost D e + omegaRealTwo * (omegaRealEdgeDrop U e * omegaRealEdgeDrop D e)) := by
    apply SComplex.sumRL_nonneg
    intro e _
    exact omegaRealYoung_lower r s _ _ hr hrs
  rw [SComplex.sumRL_add, SComplex.sumRL_add, SComplex.sumRL_mul_left,
    SComplex.sumRL_mul_left, SComplex.sumRL_mul_left] at h
  exact h

theorem omegaRational_scaled_eps (a : QStar) (ha : 𝟘 ≤ a) (k : TreeN) :
    ∃ j : TreeN, a * eps j ≤ eps k := by
  have hp : (𝟘 : QStar) < a + 𝟙 := TOField.lt_of_lt_of_le zero_lt_one (by
    have h := add_le_add_right (𝟙 : QStar) ha
    rw [zero_add] at h
    exact h)
  obtain ⟨j,hj⟩ := exists_eps_lt (mul_pos (eps_pos (K := QStar) k) (inv_pos hp))
  refine ⟨j,?_⟩
  have hb := mul_le_mul_of_nonneg_left (le_of_lt hp) (le_of_lt hj)
  rw [mul_left_comm, mul_inv_self (ne_zero_of_pos hp), mul_one] at hb
  exact le_trans (mul_le_mul_of_nonneg_right (eps_nonneg (K := QStar) j)
    (le_add_of_nonneg_right zero_le_one)) hb

end Rootless
end LocalStar
