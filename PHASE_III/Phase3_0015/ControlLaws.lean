import Phase3_0014.MatchingExistence
import Phase3_0014.DirectedCoupling
import Phase3_0014.BandwidthSelection
import Phase3_0014.PairExchange
import Phase3_0014.ResidualCouplings
import Phase3_0014.ResidualNorm
import Phase3_0014.QuaternionVolume

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "w" => p3nResponseWeight o b x ρ


theorem p3o_aligned_iff_nonneg (T : V → V) :
    p3nResponseAligned o b x ρ T ↔ ∀ i, 𝟘 ≤ c (T (u i)) (TreeN.succ i) := by
  constructor
  · intro h i
    exact p3n_aligned_forward_nonneg o b x ρ T h i
  · intro h i
    have hw : (𝟘 : TreeR QStar) ≤ w i := TreeR.le_of_lt (p3n_response_weight_pos o b x ρ i)
    have hm := TreeR.mul_le_mul_of_nonneg_left (h i) hw
    rw [mul_zero] at hm
    exact hm


theorem p3o_reverse_band_not_aligned :
    p3nBandOne o b x ρ (fun A => A₋ (J A)) ∧ ¬ p3nResponseAligned o b x ρ (fun A => A₋ (J A)) := by
  constructor
  · intro i j h1 h2 h3
    change c (A₋ (J (u i))) j = 𝟘
    rw [p3i_coeff_neg,p3n_J_band_one o b x ρ i j h1 h2 h3,neg_zero]
  · intro h
    have hc : c (A₋ (J (u TreeN.zero))) (TreeN.succ TreeN.zero) = -𝟙 := by
      rw [p3i_coeff_neg]
      change -c (J (u (p3gTwice TreeN.zero))) (TreeN.succ (p3gTwice TreeN.zero)) = -𝟙
      rw [p3i_pair_unit_J_odd,p3k_unit_coefficient_self]
    have hw := p3n_response_weight_pos o b x ρ TreeN.zero
    have hneg : -(w TreeN.zero) < 𝟘 := by
      have hh := TreeR.add_lt_add_right (-(w TreeN.zero)) hw
      rw [zero_add,add_neg_cancel] at hh
      exact hh
    have h0 := h TreeN.zero
    change 𝟘 ≤ c (A₋ (J (u TreeN.zero))) (TreeN.succ TreeN.zero) * w TreeN.zero at h0
    rw [hc,neg_mul,one_mul] at h0
    exact TreeR.not_lt_of_le h0 hneg

end


theorem p3o_det_reflect_first (a b c d e f g h i : QStar) :
    Zorn.det3 (-a) b c (-d) e f (-g) h i = -Zorn.det3 a b c d e f g h i := by
  unfold Zorn.det3 Zorn.crs
  simp only [left_distrib,mul_neg,neg_mul,neg_neg,neg_add]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3o_aligned_iff_nonneg
#print axioms LocalStar.Rootless.p3o_reverse_band_not_aligned
#print axioms LocalStar.Rootless.p3o_det_reflect_first
