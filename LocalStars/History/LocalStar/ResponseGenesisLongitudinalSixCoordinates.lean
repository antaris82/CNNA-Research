module

public import LocalStar.ResponseGenesisLongitudinalSixCarrier

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23aj3_skew_diagonal_zero {X : Op four}
    (hX : IsSkew X) (i : Child four) :
    X (LV.leaf i) (LV.leaf i) = 𝟘 :=
  eq_zero_of_eq_neg (hX (LV.leaf i) (LV.leaf i))

theorem b23aj3_skew_reverse_zero {X : Op four}
    (hX : IsSkew X) (i j : Child four)
    (hij : X (LV.leaf i) (LV.leaf j) = 𝟘) :
    X (LV.leaf j) (LV.leaf i) = 𝟘 := by
  rw [hX (LV.leaf j) (LV.leaf i), hij, neg_zero]

theorem b23aj3_zero_of_six_leaf_coordinates (X : Op four)
    (hX : b23aj2SkewGauge X)
    (h12 : X (LV.leaf q1) (LV.leaf q2) = 𝟘)
    (h13 : X (LV.leaf q1) (LV.leaf q3) = 𝟘)
    (h14 : X (LV.leaf q1) (LV.leaf q4) = 𝟘)
    (h23 : X (LV.leaf q2) (LV.leaf q3) = 𝟘)
    (h24 : X (LV.leaf q2) (LV.leaf q4) = 𝟘)
    (h34 : X (LV.leaf q3) (LV.leaf q4) = 𝟘) :
    X = (opZero : Op four) := by
  have hc : ∀ i j : Child four, comp X i j = 𝟘 := by
    intro i j
    rcases four_cases i with hi | hi | hi | hi
    · subst i
      rcases four_cases j with hj | hj | hj | hj
      · subst j
        exact b23aj3_skew_diagonal_zero hX.1 q1
      · subst j
        exact h12
      · subst j
        exact h13
      · subst j
        exact h14
    · subst i
      rcases four_cases j with hj | hj | hj | hj
      · subst j
        exact b23aj3_skew_reverse_zero hX.1 q1 q2 h12
      · subst j
        exact b23aj3_skew_diagonal_zero hX.1 q2
      · subst j
        exact h23
      · subst j
        exact h24
    · subst i
      rcases four_cases j with hj | hj | hj | hj
      · subst j
        exact b23aj3_skew_reverse_zero hX.1 q1 q3 h13
      · subst j
        exact b23aj3_skew_reverse_zero hX.1 q2 q3 h23
      · subst j
        exact b23aj3_skew_diagonal_zero hX.1 q3
      · subst j
        exact h34
    · subst i
      rcases four_cases j with hj | hj | hj | hj
      · subst j
        exact b23aj3_skew_reverse_zero hX.1 q1 q4 h14
      · subst j
        exact b23aj3_skew_reverse_zero hX.1 q2 q4 h24
      · subst j
        exact b23aj3_skew_reverse_zero hX.1 q3 q4 h34
      · subst j
        exact b23aj3_skew_diagonal_zero hX.1 q4
  have hZero : IsZeroOp X := eq_zero_of_comp hX.1 hX.2 hc
  funext u
  funext v
  exact hZero u v

theorem b23aj3_zero_iff_six_leaf_coordinates (X : Op four)
    (hX : b23aj2SkewGauge X) :
    X = (opZero : Op four) ↔
      X (LV.leaf q1) (LV.leaf q2) = 𝟘 ∧
      X (LV.leaf q1) (LV.leaf q3) = 𝟘 ∧
      X (LV.leaf q1) (LV.leaf q4) = 𝟘 ∧
      X (LV.leaf q2) (LV.leaf q3) = 𝟘 ∧
      X (LV.leaf q2) (LV.leaf q4) = 𝟘 ∧
      X (LV.leaf q3) (LV.leaf q4) = 𝟘 := by
  constructor
  · intro heq
    rw [heq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro h
    rcases h with ⟨h12, h13, h14, h23, h24, h34⟩
    exact b23aj3_zero_of_six_leaf_coordinates X hX h12 h13 h14 h23 h24 h34

end PLie
end LocalStar
