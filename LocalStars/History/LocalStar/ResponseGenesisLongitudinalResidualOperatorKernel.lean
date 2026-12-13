module

public import LocalStar.ResponseGenesisLongitudinalResidualScalarKernel

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23aj17_row4 {X : Op four}
    (hX : b23aj2SkewGauge X) (hc : CenterZero X) :
    (-(X (LV.leaf q1) (LV.leaf q4)) +
      -(X (LV.leaf q2) (LV.leaf q4))) +
        -(X (LV.leaf q3) (LV.leaf q4)) = 𝟘 := by
  have h := hX.2 (LV.leaf q4)
  rw [sumV_eq, sum4] at h
  rw [hc.2 (LV.leaf q4),
    hX.1 (LV.leaf q4) (LV.leaf q1),
    hX.1 (LV.leaf q4) (LV.leaf q2),
    hX.1 (LV.leaf q4) (LV.leaf q3),
    b23aj3_skew_diagonal_zero hX.1 q4] at h
  simpa only [zero_add, add_zero] using h

theorem b23aj17_row3 {X : Op four}
    (hX : b23aj2SkewGauge X) (hc : CenterZero X) :
    (-(X (LV.leaf q1) (LV.leaf q3)) +
      -(X (LV.leaf q2) (LV.leaf q3))) +
        X (LV.leaf q3) (LV.leaf q4) = 𝟘 := by
  have h := hX.2 (LV.leaf q3)
  rw [sumV_eq, sum4] at h
  rw [hc.2 (LV.leaf q3),
    hX.1 (LV.leaf q3) (LV.leaf q1),
    hX.1 (LV.leaf q3) (LV.leaf q2),
    b23aj3_skew_diagonal_zero hX.1 q3] at h
  simpa only [zero_add, add_zero] using h

theorem b23aj17_row2 {X : Op four}
    (hX : b23aj2SkewGauge X) (hc : CenterZero X) :
    (-(X (LV.leaf q1) (LV.leaf q2)) +
      X (LV.leaf q2) (LV.leaf q3)) +
        X (LV.leaf q2) (LV.leaf q4) = 𝟘 := by
  have h := hX.2 (LV.leaf q2)
  rw [sumV_eq, sum4] at h
  rw [hc.2 (LV.leaf q2),
    hX.1 (LV.leaf q2) (LV.leaf q1),
    b23aj3_skew_diagonal_zero hX.1 q2] at h
  simpa only [zero_add, add_zero] using h

theorem b23aj17_center_kernel (X : Op four)
    (hX : b23aj2SkewGauge X) (hc : CenterZero X)
    (h14 : b23aj4F14_24 X = 𝟘)
    (h13 : b23aj4F13_23 X = 𝟘)
    (h24 : b23aj4F24_34 X = 𝟘) :
    X = (opZero : Op four) := by
  let a : QStar := X (LV.leaf q1) (LV.leaf q2)
  let b : QStar := X (LV.leaf q1) (LV.leaf q3)
  let c : QStar := X (LV.leaf q1) (LV.leaf q4)
  let d : QStar := X (LV.leaf q2) (LV.leaf q3)
  let e : QStar := X (LV.leaf q2) (LV.leaf q4)
  let f : QStar := X (LV.leaf q3) (LV.leaf q4)
  have heq14 : c = e := by
    change c + -e = 𝟘 at h14
    exact eq_of_add_neg_eq_zero h14
  have heq13 : b = d := by
    change b + -d = 𝟘 at h13
    exact eq_of_add_neg_eq_zero h13
  have heq24 : e = f := by
    change e + -f = 𝟘 at h24
    exact eq_of_add_neg_eq_zero h24
  have h4 : (-c + -e) + -f = 𝟘 := b23aj17_row4 hX hc
  have h3 : (-b + -d) + f = 𝟘 := b23aj17_row3 hX hc
  have h2 : (-a + d) + e = 𝟘 := b23aj17_row2 hX hc
  obtain ⟨ha, hb, hc', hd, he, hf⟩ :=
    b23aj16_scalar_kernel a b c d e f
      heq14 heq13 heq24 h4 h3 h2
  exact b23aj3_zero_of_six_leaf_coordinates X hX
    ha hb hc' hd he hf

theorem b23aj17_pCarrier_kernel (X : Op four)
    (hX : b23aj2SkewGauge X) (hp : PCarrier X)
    (h14 : b23aj4F14_24 X = 𝟘)
    (h13 : b23aj4F13_23 X = 𝟘)
    (h24 : b23aj4F24_34 X = 𝟘) :
    X = (opZero : Op four) :=
  b23aj17_center_kernel X hX hp.2 h14 h13 h24

theorem b23aj17_three_center_kernel (X : Op four)
    (hX : b23aj2SkewGauge X)
    (h2 : X LV.center (LV.leaf q2) = 𝟘)
    (h3 : X LV.center (LV.leaf q3) = 𝟘)
    (h4 : X LV.center (LV.leaf q4) = 𝟘)
    (h14 : b23aj4F14_24 X = 𝟘)
    (h13 : b23aj4F13_23 X = 𝟘)
    (h24 : b23aj4F24_34 X = 𝟘) :
    X = (opZero : Op four) :=
  b23aj17_center_kernel X hX
    (b23aj15_centerZero_of_three hX h2 h3 h4) h14 h13 h24

end PLie
end LocalStar
