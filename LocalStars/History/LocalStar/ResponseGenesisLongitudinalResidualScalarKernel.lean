module

public import LocalStar.ResponseGenesisLongitudinalCenterKernel

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

theorem b23aj16_two_neg_cert :
    polyCheck ((PE.one + PE.one) * vv i0)
      (-(-vv i0 + -vv i0)) = true := by
  decide +kernel

theorem b23aj16_three_neg_cert :
    polyCheck (((PE.one + PE.one) + PE.one) * vv i0)
      (-((-vv i0 + -vv i0) + -vv i0)) = true := by
  decide +kernel

theorem b23aj16_three_ne_zero :
    ((𝟙 + 𝟙) + 𝟙 : QStar) ≠ 𝟘 := by
  have h : card (K := QStar) four b15Stage3 ≠ 𝟘 :=
    b23aj13_stage3_nonzero
  rw [b23u_stage3_card] at h
  exact h

theorem b23aj16_two_neg_sum_zero (x : QStar)
    (h : -x + -x = 𝟘) : x = 𝟘 := by
  have hp := polyCheck_sound (lookup [x]) b23aj16_two_neg_cert
  change (𝟙 + 𝟙) * x = -(-x + -x) at hp
  rw [h, neg_zero] at hp
  exact eq_zero_of_mul_eq_zero' (two_ne_zero' (K := QStar)) hp

theorem b23aj16_three_neg_sum_zero (x : QStar)
    (h : (-x + -x) + -x = 𝟘) : x = 𝟘 := by
  have hp := polyCheck_sound (lookup [x]) b23aj16_three_neg_cert
  change ((𝟙 + 𝟙) + 𝟙) * x = -((-x + -x) + -x) at hp
  rw [h, neg_zero] at hp
  exact eq_zero_of_mul_eq_zero' b23aj16_three_ne_zero hp

theorem b23aj16_scalar_kernel
    (a b c d e f : QStar)
    (h14 : c = e) (h13 : b = d) (h24 : e = f)
    (h4 : (-c + -e) + -f = 𝟘)
    (h3 : (-b + -d) + f = 𝟘)
    (h2 : (-a + d) + e = 𝟘) :
    a = 𝟘 ∧ b = 𝟘 ∧ c = 𝟘 ∧
      d = 𝟘 ∧ e = 𝟘 ∧ f = 𝟘 := by
  have h4' : (-f + -f) + -f = 𝟘 := by
    simpa only [h14, h24] using h4
  have hf : f = 𝟘 := b23aj16_three_neg_sum_zero f h4'
  have he : e = 𝟘 := h24.trans hf
  have hc : c = 𝟘 := h14.trans he
  have h3' : -d + -d = 𝟘 := by
    simpa only [h13, hf, add_zero] using h3
  have hd : d = 𝟘 := b23aj16_two_neg_sum_zero d h3'
  have hb : b = 𝟘 := h13.trans hd
  have h2' : -a = 𝟘 := by
    simpa only [hd, he, add_zero] using h2
  have ha : a = 𝟘 := neg_eq_zero' h2'
  exact ⟨ha, hb, hc, hd, he, hf⟩

end PLie
end LocalStar
