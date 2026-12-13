module

public import LocalStar.ResponseGenesisLongitudinalTriangularSurjectivity
public import LocalStar.ResponsePLieBasis

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23aj15_colZero_of_skewGauge {X : Op four}
    (hX : b23aj2SkewGauge X) : ColSumZero X := by
  intro w
  calc
    sumV four (fun u => X u w) =
        sumV four (fun u => -X w u) :=
      sumV_congr (fun u => hX.1 u w)
    _ = -sumV four (fun u => X w u) := sumV_neg _
    _ = 𝟘 := by rw [hX.2 w, neg_zero]

theorem b23aj15_center_q1_zero {X : Op four}
    (hX : b23aj2SkewGauge X)
    (h2 : X LV.center (LV.leaf q2) = 𝟘)
    (h3 : X LV.center (LV.leaf q3) = 𝟘)
    (h4 : X LV.center (LV.leaf q4) = 𝟘) :
    X LV.center (LV.leaf q1) = 𝟘 := by
  have hcc : X LV.center LV.center = 𝟘 :=
    eq_zero_of_eq_neg (hX.1 LV.center LV.center)
  have hrow := hX.2 LV.center
  rw [sumV_eq, sum4] at hrow
  simp only [hcc, h2, h3, h4, zero_add, add_zero] at hrow
  exact hrow

theorem b23aj15_centerZero_of_three {X : Op four}
    (hX : b23aj2SkewGauge X)
    (h2 : X LV.center (LV.leaf q2) = 𝟘)
    (h3 : X LV.center (LV.leaf q3) = 𝟘)
    (h4 : X LV.center (LV.leaf q4) = 𝟘) :
    CenterZero X := by
  have hcc : X LV.center LV.center = 𝟘 :=
    eq_zero_of_eq_neg (hX.1 LV.center LV.center)
  have h1 := b23aj15_center_q1_zero hX h2 h3 h4
  have hc : ∀ u : LV four, X LV.center u = 𝟘 := by
    intro u
    cases u with
    | center => exact hcc
    | leaf i =>
      rcases four_cases i with hi | hi | hi | hi
      · subst i; exact h1
      · subst i; exact h2
      · subst i; exact h3
      · subst i; exact h4
  refine ⟨hc, ?_⟩
  intro u
  rw [hX.1 u LV.center, hc u, neg_zero]

theorem b23aj15_pCarrier_of_three {X : Op four}
    (hX : b23aj2SkewGauge X)
    (h2 : X LV.center (LV.leaf q2) = 𝟘)
    (h3 : X LV.center (LV.leaf q3) = 𝟘)
    (h4 : X LV.center (LV.leaf q4) = 𝟘) :
    PCarrier X :=
  ⟨⟨hX.2, b23aj15_colZero_of_skewGauge hX⟩,
    b23aj15_centerZero_of_three hX h2 h3 h4⟩

theorem b23aj15_residual_in_CFam_span {X : Op four}
    (hX : b23aj2SkewGauge X)
    (h2 : X LV.center (LV.leaf q2) = 𝟘)
    (h3 : X LV.center (LV.leaf q3) = 𝟘)
    (h4 : X LV.center (LV.leaf q4) = 𝟘) :
    LinSpan CFam X := by
  exact (linSpan_cFam_iff X).2
    ⟨b23aj15_pCarrier_of_three hX h2 h3 h4, hX.1⟩

end PLie
end LocalStar
