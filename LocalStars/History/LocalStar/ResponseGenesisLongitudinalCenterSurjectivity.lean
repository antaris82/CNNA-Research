module

public import LocalStar.ResponseGenesisLongitudinalResidualOperatorKernel

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23aj18_triangular_center_solve
    (p q r s t u : QStar)
    (hp : p ≠ 𝟘) (hq : q ≠ 𝟘) (hr : r ≠ 𝟘)
    (x2 x3 x4 : QStar) :
    ∃ a b c : QStar,
      (a * p + b * s) + c * t = x2 ∧
      b * q + c * u = x3 ∧
      c * r = x4 := by
  let c : QStar := x4 * inv r
  let b : QStar := (x3 + -(c * u)) * inv q
  let a : QStar := (x2 + -(b * s + c * t)) * inv p
  have hc : c * r = x4 := b23aj14_inv_right x4 r hr
  have hb : b * q + c * u = x3 :=
    b23aj14_cancel_right x3 (c * u) q hq
  have ha : a * p + (b * s + c * t) = x2 :=
    b23aj14_cancel_right x2 (b * s + c * t) p hp
  refine ⟨a, b, c, ?_, hb, hc⟩
  rw [add_assoc]
  exact ha

theorem b23aj18_first_center_surjective (x2 x3 x4 : QStar) :
    ∃ a b c : QStar,
      b23aj4First a b c LV.center (LV.leaf q2) = x2 ∧
      b23aj4First a b c LV.center (LV.leaf q3) = x3 ∧
      b23aj4First a b c LV.center (LV.leaf q4) = x4 := by
  let p : QStar := b23ajW12 LV.center (LV.leaf q2)
  let q : QStar := b23ajW23 LV.center (LV.leaf q3)
  let r : QStar := b23ajW34 LV.center (LV.leaf q4)
  let s : QStar := b23ajW23 LV.center (LV.leaf q2)
  let t : QStar := b23ajW34 LV.center (LV.leaf q2)
  let u : QStar := b23ajW34 LV.center (LV.leaf q3)
  have hp : p ≠ 𝟘 := b23aj_W12_entry_ne_zero
  have hq : q ≠ 𝟘 := b23aj_W23_entry_ne_zero
  have hr : r ≠ 𝟘 := b23aj_W34_entry_ne_zero
  obtain ⟨a, b, c, h2, h3, h4⟩ :=
    b23aj18_triangular_center_solve p q r s t u
      hp hq hr x2 x3 x4
  refine ⟨a, b, c, ?_, ?_, ?_⟩
  · change (a * p + b * s) + c * t = x2
    exact h2
  · change (a * b23ajW12 LV.center (LV.leaf q3) + b * q) +
      c * u = x3
    rw [b23aj_W12_q3_zero LV.center, mul_zero, zero_add]
    exact h3
  · change (a * b23ajW12 LV.center (LV.leaf q4) +
      b * b23ajW23 LV.center (LV.leaf q4)) + c * r = x4
    simp only [b23aj_W12_q4_zero LV.center,
      b23aj_W23_q4_zero LV.center, mul_zero, zero_add]
    exact h4

theorem b23aj18_match_three_center (X : Op four) :
    ∃ a b c : QStar,
      b23aj4First a b c LV.center (LV.leaf q2) =
        X LV.center (LV.leaf q2) ∧
      b23aj4First a b c LV.center (LV.leaf q3) =
        X LV.center (LV.leaf q3) ∧
      b23aj4First a b c LV.center (LV.leaf q4) =
        X LV.center (LV.leaf q4) :=
  b23aj18_first_center_surjective
    (X LV.center (LV.leaf q2))
    (X LV.center (LV.leaf q3))
    (X LV.center (LV.leaf q4))

theorem b23aj18_first_F14_zero (a b c : QStar) :
    b23aj4F14_24 (b23aj4First a b c) = 𝟘 := by
  have h1 : aj13Diff q1 q2 q4 b23ajW12 = 𝟘 :=
    b23aj5_F14_W12_zero
  have h2 : aj13Diff q1 q2 q4 b23ajW23 = 𝟘 :=
    b23aj5_F14_W23_zero
  have h3 : aj13Diff q1 q2 q4 b23ajW34 = 𝟘 :=
    b23aj5_F14_W34_zero
  change aj13Diff q1 q2 q4 (b23aj4First a b c) = 𝟘
  simp only [b23aj4First, b23aj13_diff_add, b23aj13_diff_smul,
    h1, h2, h3, mul_zero, add_zero]

theorem b23aj18_first_F13_zero (a b c : QStar) :
    b23aj4F13_23 (b23aj4First a b c) = 𝟘 := by
  have h1 : aj13Diff q1 q2 q3 b23ajW12 = 𝟘 :=
    b23aj5_F13_W12_zero
  have h2 : aj13Diff q1 q2 q3 b23ajW23 = 𝟘 :=
    b23aj5_F13_W23_zero
  have h3 : aj13Diff q1 q2 q3 b23ajW34 = 𝟘 :=
    b23aj5_F13_W34_zero
  change aj13Diff q1 q2 q3 (b23aj4First a b c) = 𝟘
  simp only [b23aj4First, b23aj13_diff_add, b23aj13_diff_smul,
    h1, h2, h3, mul_zero, add_zero]

theorem b23aj18_first_F24_zero (a b c : QStar) :
    b23aj4F24_34 (b23aj4First a b c) = 𝟘 := by
  have h1 : aj13Diff q2 q3 q4 b23ajW12 = 𝟘 :=
    b23aj5_F24_W12_zero
  have h2 : aj13Diff q2 q3 q4 b23ajW23 = 𝟘 :=
    b23aj5_F24_W23_zero
  have h3 : aj13Diff q2 q3 q4 b23ajW34 = 𝟘 :=
    b23aj5_F24_W34_zero
  change aj13Diff q2 q3 q4 (b23aj4First a b c) = 𝟘
  simp only [b23aj4First, b23aj13_diff_add, b23aj13_diff_smul,
    h1, h2, h3, mul_zero, add_zero]

end PLie
end LocalStar
