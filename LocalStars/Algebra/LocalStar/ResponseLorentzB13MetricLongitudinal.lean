module

public import LocalStar.ResponseLorentzB13MetricCross

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b13n_natCast_four :
    natCast (K := QStar) four = b12gFour := by
  have hfour : four = TreeN.two * TreeN.two := by decide +kernel
  have htwo : natCast (K := QStar) TreeN.two = 𝟙 + 𝟙 := by
    change (𝟙 : QStar) + (𝟙 + 𝟘) = 𝟙 + 𝟙
    rw [add_zero]
  rw [hfour, natCast_mul, htwo]
  rfl

theorem b13n_pair_longitudinal :
    b13mPair b13c_longitudinal b13c_longitudinal =
      𝟙 + a3Quarter := by
  unfold b13mPair
  rw [sumV_eq]
  simp only [b13c_longitudinal_center]
  have hs :
      sumC four (fun i => b13c_longitudinal (LV.leaf i) *
        b13c_longitudinal (LV.leaf i)) =
      sumC four (fun _ : Child four => a3Quarter * a3Quarter) := by
    apply sumC_congr
    intro i
    simp only [b13c_longitudinal_leaf]
  rw [hs, sumC_const, b13n_natCast_four]
  change (-𝟙 : QStar) * -𝟙 +
    b12gFour * (a3Quarter * a3Quarter) = 𝟙 + a3Quarter
  rw [neg_mul_neg, one_mul, ← mul_assoc,
      b12g_four_mul_quarter, one_mul]

theorem b13n_gram_longitudinal :
    b13mGram b13c_longitudinal b13c_longitudinal =
      𝟙 + a3Quarter :=
  b13m_gram_longitudinal.trans b13n_pair_longitudinal

end PLie
end LocalStar
