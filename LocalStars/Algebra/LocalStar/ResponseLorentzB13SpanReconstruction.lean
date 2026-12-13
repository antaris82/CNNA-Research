module

public import LocalStar.ResponseLorentzB13SpanPrelude

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

def b13sA : PE := vv i0
def b13sB : PE := vv i1
def b13sC : PE := vv i2
def b13sD : PE := vv i3
def b13sH : PE := vv i4

def b13sSum : PE := PE.zero + b13sA + b13sB + b13sC + b13sD
def b13sT1 : PE := b13sA + b13sB + -b13sC + -b13sD
def b13sT2 : PE := b13sA + -b13sB + b13sC + -b13sD
def b13sT3 : PE := b13sA + -b13sB + -b13sC + b13sD

def b13sPoly (s1 s2 s3 : Bool) : PE :=
  PE.zero + b13sSum * (b13sH * b13sH) +
    (b13sH * b13sT1) * (if s1 then b13sH else -b13sH) +
    (b13sH * b13sT2) * (if s2 then b13sH else -b13sH) +
    (b13sH * b13sT3) * (if s3 then b13sH else -b13sH)

def b13sTarget (x : PE) : PE :=
  ((PE.one + PE.one) * b13sH) * (((PE.one + PE.one) * b13sH) * x)

def b13sFormula (s1 s2 s3 : Bool) (a b c d : QStar) : QStar :=
  𝟘 + (𝟘 + a + b + c + d) * (hf * hf) +
    (hf * (a + b + -c + -d)) * (if s1 then hf else -hf) +
    (hf * (a + -b + c + -d)) * (if s2 then hf else -hf) +
    (hf * (a + -b + -c + d)) * (if s3 then hf else -hf)

theorem b13s_cert_1 :
    polyCheck (b13sPoly true true true) (b13sTarget b13sA) = true := by
  decide +kernel


theorem b13s_cert_2 :
    polyCheck (b13sPoly true false false) (b13sTarget b13sB) = true := by
  decide +kernel


theorem b13s_cert_3 :
    polyCheck (b13sPoly false true false) (b13sTarget b13sC) = true := by
  decide +kernel


theorem b13s_cert_4 :
    polyCheck (b13sPoly false false true) (b13sTarget b13sD) = true := by
  decide +kernel

theorem b13s_formula_1 (a b c d : QStar) :
    b13sFormula true true true a b c d = a := by
  have h := polyCheck_sound (lookup [a, b, c, d, hf]) b13s_cert_1
  change b13sFormula true true true a b c d =
    ((𝟙 + 𝟙) * hf) * (((𝟙 + 𝟙) * hf) * a) at h
  simpa only [two_hf, one_mul] using h

theorem b13s_formula_2 (a b c d : QStar) :
    b13sFormula true false false a b c d = b := by
  have h := polyCheck_sound (lookup [a, b, c, d, hf]) b13s_cert_2
  change b13sFormula true false false a b c d =
    ((𝟙 + 𝟙) * hf) * (((𝟙 + 𝟙) * hf) * b) at h
  simpa only [two_hf, one_mul] using h

theorem b13s_formula_3 (a b c d : QStar) :
    b13sFormula false true false a b c d = c := by
  have h := polyCheck_sound (lookup [a, b, c, d, hf]) b13s_cert_3
  change b13sFormula false true false a b c d =
    ((𝟙 + 𝟙) * hf) * (((𝟙 + 𝟙) * hf) * c) at h
  simpa only [two_hf, one_mul] using h

theorem b13s_formula_4 (a b c d : QStar) :
    b13sFormula false false true a b c d = d := by
  have h := polyCheck_sound (lookup [a, b, c, d, hf]) b13s_cert_4
  change b13sFormula false false true a b c d =
    ((𝟙 + 𝟙) * hf) * (((𝟙 + 𝟙) * hf) * d) at h
  simpa only [two_hf, one_mul] using h

theorem b13s_leaf_1 (v : LV four → QStar) :
    b13yCombine (b13hCoeff v) (LV.leaf q1) = v (LV.leaf q1) := by
  unfold b13yCombine
  rw [sum4]
  simp only [b13h_coeff_q1, b13h_coeff_q2, b13h_coeff_q3, b13h_coeff_q4,
    b13x_basis_q1, b13x_basis_q2, b13x_basis_q3, b13x_basis_q4,
    b13c_longitudinal_leaf,
    b13t_transverse_1_leaf_1, b13t_transverse_2_leaf_1,
    b13t_transverse_3_leaf_1]
  unfold b13hLeafSum
  rw [sum4, a3Quarter_eq_hf_sq]
  change b13sFormula true true true
    (v (LV.leaf q1)) (v (LV.leaf q2))
    (v (LV.leaf q3)) (v (LV.leaf q4)) = v (LV.leaf q1)
  exact b13s_formula_1 _ _ _ _

theorem b13s_leaf_2 (v : LV four → QStar) :
    b13yCombine (b13hCoeff v) (LV.leaf q2) = v (LV.leaf q2) := by
  unfold b13yCombine
  rw [sum4]
  simp only [b13h_coeff_q1, b13h_coeff_q2, b13h_coeff_q3, b13h_coeff_q4,
    b13x_basis_q1, b13x_basis_q2, b13x_basis_q3, b13x_basis_q4,
    b13c_longitudinal_leaf,
    b13t_transverse_1_leaf_2, b13t_transverse_2_leaf_2,
    b13t_transverse_3_leaf_2]
  unfold b13hLeafSum
  rw [sum4, a3Quarter_eq_hf_sq]
  change b13sFormula true false false
    (v (LV.leaf q1)) (v (LV.leaf q2))
    (v (LV.leaf q3)) (v (LV.leaf q4)) = v (LV.leaf q2)
  exact b13s_formula_2 _ _ _ _

theorem b13s_leaf_3 (v : LV four → QStar) :
    b13yCombine (b13hCoeff v) (LV.leaf q3) = v (LV.leaf q3) := by
  unfold b13yCombine
  rw [sum4]
  simp only [b13h_coeff_q1, b13h_coeff_q2, b13h_coeff_q3, b13h_coeff_q4,
    b13x_basis_q1, b13x_basis_q2, b13x_basis_q3, b13x_basis_q4,
    b13c_longitudinal_leaf,
    b13t_transverse_1_leaf_3, b13t_transverse_2_leaf_3,
    b13t_transverse_3_leaf_3]
  unfold b13hLeafSum
  rw [sum4, a3Quarter_eq_hf_sq]
  change b13sFormula false true false
    (v (LV.leaf q1)) (v (LV.leaf q2))
    (v (LV.leaf q3)) (v (LV.leaf q4)) = v (LV.leaf q3)
  exact b13s_formula_3 _ _ _ _

theorem b13s_leaf_4 (v : LV four → QStar) :
    b13yCombine (b13hCoeff v) (LV.leaf q4) = v (LV.leaf q4) := by
  unfold b13yCombine
  rw [sum4]
  simp only [b13h_coeff_q1, b13h_coeff_q2, b13h_coeff_q3, b13h_coeff_q4,
    b13x_basis_q1, b13x_basis_q2, b13x_basis_q3, b13x_basis_q4,
    b13c_longitudinal_leaf,
    b13t_transverse_1_leaf_4, b13t_transverse_2_leaf_4,
    b13t_transverse_3_leaf_4]
  unfold b13hLeafSum
  rw [sum4, a3Quarter_eq_hf_sq]
  change b13sFormula false false true
    (v (LV.leaf q1)) (v (LV.leaf q2))
    (v (LV.leaf q3)) (v (LV.leaf q4)) = v (LV.leaf q4)
  exact b13s_formula_4 _ _ _ _

theorem b13s_leaf_all (v : LV four → QStar) (i : Child four) :
    b13yCombine (b13hCoeff v) (LV.leaf i) = v (LV.leaf i) := by
  rcases four_cases i with hi | hi | hi | hi
  · subst i
    exact b13s_leaf_1 v
  · subst i
    exact b13s_leaf_2 v
  · subst i
    exact b13s_leaf_3 v
  · subst i
    exact b13s_leaf_4 v

theorem b13s_span_zeroSum (v : LV four → QStar)
    (hz : sumV four v = 𝟘) :
    ∀ u : LV four, b13yCombine (b13hCoeff v) u = v u := by
  have hleaf :
      b13hLeafSum (b13yCombine (b13hCoeff v)) = b13hLeafSum v := by
    unfold b13hLeafSum
    apply sumC_congr
    intro i
    exact b13s_leaf_all v i
  intro u
  cases u with
  | center =>
      calc
        b13yCombine (b13hCoeff v) LV.center =
            -b13hLeafSum (b13yCombine (b13hCoeff v)) :=
          b13h_zeroSum_center _ (b13h_combine_zeroSum _)
        _ = -b13hLeafSum v :=
          congrArg (fun x : QStar => -x) hleaf
        _ = v LV.center := (b13h_zeroSum_center v hz).symm
  | leaf i =>
      exact b13s_leaf_all v i

end PLie
end LocalStar
