module

public import LocalStar.ResponseLorentzNormalization

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

theorem b12h_ten_ne_zero : b12dTen ≠ 𝟘 := by
  have h1 : (𝟘 : QStar) < 𝟙 := zero_lt_one
  have h2 : (𝟘 : QStar) < 𝟙 + 𝟙 :=
    lt_trans h1 (lt_add_of_pos_right h1)
  have h3 : (𝟘 : QStar) < b12dThree :=
    lt_trans h2 (lt_add_of_pos_right h1)
  have h5 : (𝟘 : QStar) < b12dThree + (𝟙 + 𝟙) :=
    lt_trans h3 (lt_add_of_pos_right h2)
  have h7 : (𝟘 : QStar) < b12dSeven :=
    lt_trans h5 (lt_add_of_pos_right h2)
  have h10 : (𝟘 : QStar) < b12dTen :=
    lt_trans h7 (lt_add_of_pos_right h3)
  exact ne_zero_of_pos h10

/-- The normalization is injective among symmetric DoubleZero invariant forms. -/
theorem b12h_normalization_injective (G H : Op four)
    (hG : b12Admissible G) (hH : b12Admissible H)
    (hn : b12bNormalization G = b12bNormalization H) : G = H := by
  have hS1 : b12fColumnSum G q1 = b12fColumnSum H q1 := by
    apply mul_left_cancel' b12h_ten_ne_zero
    calc
      b12dTen * b12fColumnSum G q1 =
          (𝟙 + 𝟙) * b12bNormalization G :=
        (b12g_normalization_relation G hG.1 hG.2.1 hG.2.2).symm
      _ = (𝟙 + 𝟙) * b12bNormalization H := by rw [hn]
      _ = b12dTen * b12fColumnSum H q1 :=
        b12g_normalization_relation H hH.1 hH.2.1 hH.2.2
  have hSj (j : Child four) :
      b12fColumnSum G j = b12fColumnSum H j := by
    calc
      b12fColumnSum G j = b12fColumnSum G q1 :=
        b12g_column_sums_equal G hG.1 hG.2.1 hG.2.2 j q1
      _ = b12fColumnSum H q1 := hS1
      _ = b12fColumnSum H j :=
        (b12g_column_sums_equal H hH.1 hH.2.1 hH.2.2 j q1).symm
  apply b12b_doubleZero_ext_leaves hG.1 hH.1
  intro i j
  cases Child.decEq i j with
  | isTrue hij =>
      subst j
      apply b12d_two_cancel
      calc
        (𝟙 + 𝟙) * G (LV.leaf i) (LV.leaf i) =
            -(b12dSeven * b12fColumnSum G i) :=
          b12g_diagonal_relation G hG.1 hG.2.1 hG.2.2 i
        _ = -(b12dSeven * b12fColumnSum H i) := by rw [hSj i]
        _ = (𝟙 + 𝟙) * H (LV.leaf i) (LV.leaf i) :=
          (b12g_diagonal_relation H hH.1 hH.2.1 hH.2.2 i).symm
  | isFalse hij =>
      apply b12d_two_cancel
      calc
        (𝟙 + 𝟙) * G (LV.leaf i) (LV.leaf j) =
            b12dThree * b12fColumnSum G j :=
          b12g_offdiag_relation G hG.1 hG.2.1 hG.2.2 i j hij
        _ = b12dThree * b12fColumnSum H j := by rw [hSj j]
        _ = (𝟙 + 𝟙) * H (LV.leaf i) (LV.leaf j) :=
          (b12g_offdiag_relation H hH.1 hH.2.1 hH.2.2 i j hij).symm

/-- Concrete leaf block of the previously defined P-projector. -/
theorem b12h_pfull_leaf (i j : Child four) :
    Pfull (LV.leaf i) (LV.leaf j) = delta j 𝟙 i + -a3Quarter := by
  change
    ind (K := QStar) true * ind true *
      (delta j 𝟙 i + -inv (card (K := QStar) four (fun _ => true))) =
        delta j 𝟙 i + -a3Quarter
  rw [ind_true, one_mul, one_mul]
  rfl

/-- A polynomial certificate for the exact unit normalization of Q-P. -/
theorem b12h_raw_norm_cert :
    polyCheck
      (((-vv i0 + -(-vv i1)) + -(-vv i1)) +
        -((((PE.one + -vv i0) + -(PE.one + -vv i1)) +
          -(PE.one + -vv i1))))
      PE.one = true := by
  decide +kernel

/-- The existing leaf-pair normalization sends the response-derived J to one. -/
theorem b12h_raw_norm : b12bNormalization b12RawForm = 𝟙 := by
  unfold b12bNormalization b12RawForm
  change
    (Qfull (LV.leaf q1) (LV.leaf q2) +
      -Pfull (LV.leaf q1) (LV.leaf q2)) +
    - (Qfull (LV.leaf q1) (LV.leaf q1) +
      -Pfull (LV.leaf q1) (LV.leaf q1)) = 𝟙
  rw [a3_qfull_leaf_leaf q1 q2, a3_qfull_leaf_leaf q1 q1,
      b12h_pfull_leaf q1 q2, b12h_pfull_leaf q1 q1]
  rw [delta_ne (𝟙 : QStar) q12, delta_self]
  simp only [zero_add]
  have h := polyCheck_sound
    (lookup [FullLie.sInv four, a3Quarter]) b12h_raw_norm_cert
  change
    ((-FullLie.sInv four + -(-a3Quarter)) + -(-a3Quarter)) +
      -(((𝟙 + -FullLie.sInv four) + -(𝟙 + -a3Quarter)) +
        -(𝟙 + -a3Quarter)) = 𝟙 at h
  exact h

/-- Scalar multiplication commutes with the existing leaf-pair normalization. -/
theorem b12h_norm_smul (c : QStar) :
    b12bNormalization (opSmul c b12RawForm) = c := by
  calc
    b12bNormalization (opSmul c b12RawForm) =
        c * b12RawForm (LV.leaf q1) (LV.leaf q2) +
          -(c * b12RawForm (LV.leaf q1) (LV.leaf q1)) := rfl
    _ = c * (b12RawForm (LV.leaf q1) (LV.leaf q2) +
          -b12RawForm (LV.leaf q1) (LV.leaf q1)) := by
      rw [left_distrib, mul_neg]
    _ = c * b12bNormalization b12RawForm := rfl
    _ = c := by rw [b12h_raw_norm, mul_one]

/-- B1.2b, unconditional and without new assumptions. -/
theorem b12h_target : b12Target := by
  intro G
  constructor
  · intro hG
    refine ⟨b12bNormalization G, ?_⟩
    apply b12h_normalization_injective G
      (opSmul (b12bNormalization G) b12RawForm)
      hG (b12Smul_admissible (b12bNormalization G))
    rw [b12h_norm_smul]
  · exact b12Target_reverse G

end PLie
end LocalStar
