module

public import LocalStar.ResponseGenesisLongitudinalCenterSurjectivity

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23aj19_carrier_add {X Y : Op four}
    (hX : b23aj2SkewGauge X) (hY : b23aj2SkewGauge Y) :
    b23aj2SkewGauge (opAdd X Y) := by
  constructor
  · intro u v
    change X u v + Y u v = -(X v u + Y v u)
    rw [hX.1 u v, hY.1 u v, neg_add]
  · exact rowZero_add hX.2 hY.2

theorem b23aj19_carrier_smul (a : QStar) {X : Op four}
    (hX : b23aj2SkewGauge X) :
    b23aj2SkewGauge (opSmul a X) := by
  constructor
  · intro u v
    change a * X u v = -(a * X v u)
    rw [hX.1 u v, mul_neg]
  · exact rowZero_smul a hX.2

theorem b23aj19_carrier_sub {X Y : Op four}
    (hX : b23aj2SkewGauge X) (hY : b23aj2SkewGauge Y) :
    b23aj2SkewGauge (opSub X Y) := by
  constructor
  · intro u v
    change X u v + -Y u v = -(X v u + -Y v u)
    rw [hX.1 u v, hY.1 u v, neg_add, neg_neg]
  · intro u
    change sumV four (fun v => X u v + -Y u v) = 𝟘
    rw [sumV_sub, hX.2 u, hY.2 u, add_neg_cancel]

theorem b23aj19_first_carrier (a b c : QStar) :
    b23aj2SkewGauge (b23aj4First a b c) :=
  b23aj19_carrier_add
    (b23aj19_carrier_add
      (b23aj19_carrier_smul a b23aj2_W12_carrier)
      (b23aj19_carrier_smul b b23aj2_W23_carrier))
    (b23aj19_carrier_smul c b23aj2_W34_carrier)

theorem b23aj19_second_carrier (d e f : QStar) :
    b23aj2SkewGauge (b23aj4Second d e f) :=
  b23aj19_carrier_add
    (b23aj19_carrier_add
      (b23aj19_carrier_smul d b23aj2_B12_carrier)
      (b23aj19_carrier_smul e b23aj2_B13_carrier))
    (b23aj19_carrier_smul f b23aj2_B23_carrier)

theorem b23aj19_six_carrier (a b c d e f : QStar) :
    b23aj2SkewGauge (b23aj4Six a b c d e f) :=
  b23aj19_carrier_add
    (b23aj19_first_carrier a b c)
    (b23aj19_second_carrier d e f)

theorem b23aj19_scalar_sub (a b c d : QStar) :
    (a + -b) + -(c + -d) =
      (a + -c) + -(b + -d) := by
  calc
    (a + -b) + -(c + -d) =
        (a + -c) + (-b + -(-d)) :=
      b23aj13_scalar_add a (-b) c (-d)
    _ = (a + -c) + -(b + -d) := by
      rw [neg_add]

theorem b23aj19_diff_sub (i j k : Child four) (X Y : Op four) :
    aj13Diff i j k (opSub X Y) =
      aj13Diff i j k X + -aj13Diff i j k Y := by
  change
    (X (LV.leaf i) (LV.leaf k) + -Y (LV.leaf i) (LV.leaf k)) +
      -(X (LV.leaf j) (LV.leaf k) + -Y (LV.leaf j) (LV.leaf k)) =
    (X (LV.leaf i) (LV.leaf k) + -X (LV.leaf j) (LV.leaf k)) +
      -(Y (LV.leaf i) (LV.leaf k) + -Y (LV.leaf j) (LV.leaf k))
  exact b23aj19_scalar_sub _ _ _ _

theorem b23aj19_eq_of_six_measurements (X Y : Op four)
    (hX : b23aj2SkewGauge X) (hY : b23aj2SkewGauge Y)
    (h2 : X LV.center (LV.leaf q2) = Y LV.center (LV.leaf q2))
    (h3 : X LV.center (LV.leaf q3) = Y LV.center (LV.leaf q3))
    (h4 : X LV.center (LV.leaf q4) = Y LV.center (LV.leaf q4))
    (h14 : b23aj4F14_24 X = b23aj4F14_24 Y)
    (h13 : b23aj4F13_23 X = b23aj4F13_23 Y)
    (h24 : b23aj4F24_34 X = b23aj4F24_34 Y) :
    X = Y := by
  have hzero : opSub X Y = (opZero : Op four) := by
    apply b23aj17_three_center_kernel (opSub X Y)
      (b23aj19_carrier_sub hX hY)
    · change X LV.center (LV.leaf q2) + -Y LV.center (LV.leaf q2) = 𝟘
      rw [h2, add_neg_cancel]
    · change X LV.center (LV.leaf q3) + -Y LV.center (LV.leaf q3) = 𝟘
      rw [h3, add_neg_cancel]
    · change X LV.center (LV.leaf q4) + -Y LV.center (LV.leaf q4) = 𝟘
      rw [h4, add_neg_cancel]
    · change aj13Diff q1 q2 q4 (opSub X Y) = 𝟘
      change aj13Diff q1 q2 q4 X = aj13Diff q1 q2 q4 Y at h14
      rw [b23aj19_diff_sub, h14, add_neg_cancel]
    · change aj13Diff q1 q2 q3 (opSub X Y) = 𝟘
      change aj13Diff q1 q2 q3 X = aj13Diff q1 q2 q3 Y at h13
      rw [b23aj19_diff_sub, h13, add_neg_cancel]
    · change aj13Diff q2 q3 q4 (opSub X Y) = 𝟘
      change aj13Diff q2 q3 q4 X = aj13Diff q2 q3 q4 Y at h24
      rw [b23aj19_diff_sub, h24, add_neg_cancel]
  funext u
  funext v
  have hh := congrArg (fun Z : Op four => Z u v) hzero
  change X u v + -Y u v = 𝟘 at hh
  exact eq_of_add_neg_eq_zero hh

theorem b23aj19_six_spanning (X : Op four)
    (hX : b23aj2SkewGauge X) :
    ∃ a b c d e f : QStar, X = b23aj4Six a b c d e f := by
  obtain ⟨d, e, f, hd14, hd13, hd24⟩ := b23aj14_match_three X
  let Y : Op four := b23aj4Second d e f
  obtain ⟨a, b, c, ha2, ha3, ha4⟩ :=
    b23aj18_first_center_surjective
      (X LV.center (LV.leaf q2) + -Y LV.center (LV.leaf q2))
      (X LV.center (LV.leaf q3) + -Y LV.center (LV.leaf q3))
      (X LV.center (LV.leaf q4) + -Y LV.center (LV.leaf q4))
  let Z : Op four := b23aj4Six a b c d e f
  have hZ : b23aj2SkewGauge Z := b23aj19_six_carrier a b c d e f
  have h2 : X LV.center (LV.leaf q2) = Z LV.center (LV.leaf q2) := by
    change X LV.center (LV.leaf q2) =
      b23aj4First a b c LV.center (LV.leaf q2) + Y LV.center (LV.leaf q2)
    rw [ha2, sub_add_cancel']
  have h3 : X LV.center (LV.leaf q3) = Z LV.center (LV.leaf q3) := by
    change X LV.center (LV.leaf q3) =
      b23aj4First a b c LV.center (LV.leaf q3) + Y LV.center (LV.leaf q3)
    rw [ha3, sub_add_cancel']
  have h4 : X LV.center (LV.leaf q4) = Z LV.center (LV.leaf q4) := by
    change X LV.center (LV.leaf q4) =
      b23aj4First a b c LV.center (LV.leaf q4) + Y LV.center (LV.leaf q4)
    rw [ha4, sub_add_cancel']
  have h14 : b23aj4F14_24 X = b23aj4F14_24 Z := by
    have h := b23aj13_diff_add q1 q2 q4
      (b23aj4First a b c) Y
    change b23aj4F14_24 Z =
      b23aj4F14_24 (b23aj4First a b c) + b23aj4F14_24 Y at h
    rw [b23aj18_first_F14_zero, zero_add] at h
    exact hd14.symm.trans h.symm
  have h13 : b23aj4F13_23 X = b23aj4F13_23 Z := by
    have h := b23aj13_diff_add q1 q2 q3
      (b23aj4First a b c) Y
    change b23aj4F13_23 Z =
      b23aj4F13_23 (b23aj4First a b c) + b23aj4F13_23 Y at h
    rw [b23aj18_first_F13_zero, zero_add] at h
    exact hd13.symm.trans h.symm
  have h24 : b23aj4F24_34 X = b23aj4F24_34 Z := by
    have h := b23aj13_diff_add q2 q3 q4
      (b23aj4First a b c) Y
    change b23aj4F24_34 Z =
      b23aj4F24_34 (b23aj4First a b c) + b23aj4F24_34 Y at h
    rw [b23aj18_first_F24_zero, zero_add] at h
    exact hd24.symm.trans h.symm
  exact ⟨a, b, c, d, e, f,
    b23aj19_eq_of_six_measurements X Z hX hZ
      h2 h3 h4 h14 h13 h24⟩

end PLie
end LocalStar
