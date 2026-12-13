import Rootless_Global.G0j47StrongEnergyLimitUniqueness

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaReal_square_le_upper
    (x r : TreeR QStar)
    (hr : (𝟘 : TreeR QStar) < r)
    (hs : x * x ≤ r * r) : x ≤ r := by
  apply TreeR.le_of_not_lt
  intro hx
  have hxpos : (𝟘 : TreeR QStar) < x := TreeR.lt_trans hr hx
  have h₁ : r * r < r * x :=
    TreeR.mul_lt_mul_of_pos_left hr hx
  have h₂ : r * x < x * x := by
    have h := TreeR.mul_lt_mul_of_pos_left hxpos hx
    rw [mul_comm r x]
    exact h
  exact TreeR.not_lt_of_le hs (TreeR.lt_trans h₁ h₂)

theorem omegaReal_square_le_neg_upper
    (x r : TreeR QStar)
    (hr : (𝟘 : TreeR QStar) < r)
    (hs : x * x ≤ r * r) : -x ≤ r := by
  apply omegaReal_square_le_upper (-x) r hr
  rw [neg_mul_neg]
  exact hs

theorem omegaReal_square_le_two_sided
    (x r : TreeR QStar)
    (hr : (𝟘 : TreeR QStar) < r)
    (hs : x * x ≤ r * r) : x ≤ r ∧ -x ≤ r :=
  ⟨omegaReal_square_le_upper x r hr hs,
    omegaReal_square_le_neg_upper x r hr hs⟩

theorem omegaPinnedRealStrongConverges_edgewise
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (h : OmegaPinnedRealStrongConverges V L) :
    OmegaPinnedRealEdgewiseConverges V L := by
  intro e k
  obtain ⟨N, hN⟩ :=
    omegaPinnedRealStrongConverges_edgeCost_small V L h e (k + k)
  refine ⟨N, ?_⟩
  intro n hn
  let a : TreeR QStar := omegaRealEdgeDrop L.potential e
  let b : TreeR QStar := omegaRealEdgeDrop (V n).potential e
  let r : TreeR QStar := TreeR.ofQ (eps (K := QStar) k)
  have hs : (a + -b) * (a + -b) ≤ r * r := by
    have hb := hN n hn
    unfold omegaRealEdgeCost at hb
    rw [omegaRealEdgeDrop_sub] at hb
    change (a + -b) * (a + -b) ≤
      TreeR.ofQ (eps (K := QStar) (k + k)) at hb
    rw [eps_add k k, TreeR.ofQ_mul] at hb
    exact hb
  have hr : (𝟘 : TreeR QStar) < r := by
    change TreeR.ofQ (𝟘 : QStar) < TreeR.ofQ (eps (K := QStar) k)
    exact TreeR.ofQ_lt_ofQ (eps_pos (K := QStar) k)
  obtain ⟨hupper, hneg⟩ := omegaReal_square_le_two_sided (a + -b) r hr hs
  have hL : a ≤ b + r := by
    have ht := TreeR.add_le_add_right b hupper
    rw [add_assoc, neg_add_cancel, add_zero, add_comm r b] at ht
    exact ht
  have hV : b ≤ a + r := by
    rw [CRing.neg_sub' b a] at hneg
    have ht := TreeR.add_le_add_right a hneg
    rw [add_assoc, neg_add_cancel, add_zero, add_comm r a] at ht
    exact ht
  exact ⟨hV, hL⟩

theorem omegaPinnedRealStrongLimit_unique_from_edgewise
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (A B : OmegaPinnedRealEnergyCarrier anchor)
    (hA : OmegaPinnedRealStrongConverges V A)
    (hB : OmegaPinnedRealStrongConverges V B) : A = B :=
  omegaPinnedRealEdgewiseLimit_unique V A B
    (omegaPinnedRealStrongConverges_edgewise V A hA)
    (omegaPinnedRealStrongConverges_edgewise V B hB)

end Rootless
end LocalStar
