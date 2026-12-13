module

public import LocalStar.ResponseGenesisActualCliffordCoordinates

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

def b22fOuter (i : Child four) (a b : QStar) : LV four → QStar :=
  fun u => a3ProjectedInc i u * a + b13c_longitudinal u * b

def b22fRawLeaf (i j : Child four) (a b h z : QStar) : QStar :=
  (delta i z j + -(h * h)) * a + (h * h) * b

def b22fRawRead (i : Child four) (a b h z : QStar) : Cliff.V4 QStar :=
  let x1 := b22fRawLeaf i q1 a b h z
  let x2 := b22fRawLeaf i q2 a b h z
  let x3 := b22fRawLeaf i q3 a b h z
  let x4 := b22fRawLeaf i q4 a b h z
  ⟨(((𝟘 + x1) + x2) + x3) + x4,
   h * (x1 + x2 + -x3 + -x4),
   h * (x1 + -x2 + x3 + -x4),
   h * (x1 + -x2 + -x3 + x4)⟩

theorem b22f_outer_leaf (i j : Child four) (a b : QStar) :
    b22fOuter i a b (LV.leaf j) = b22fRawLeaf i j a b hf 𝟙 := by
  unfold b22fOuter b22fRawLeaf
  rw [a3_projectedInc_leaf, b13c_longitudinal_leaf]
  change (delta i 𝟙 j + -a3Quarter) * a + a3Quarter * b = _
  rw [a3Quarter_eq_hf_sq]

theorem b22f_frame_read_raw (i : Child four) (a b : QStar) :
    b22FrameRead (b22fOuter i a b) = b22fRawRead i a b hf 𝟙 := by
  apply Cliff.v4_ext
  · change b13hCoeff (b22fOuter i a b) q1 =
      (b22fRawRead i a b hf 𝟙).y1
    rw [b13h_coeff_q1]
    unfold b13hLeafSum
    rw [sum4]
    rw [b22f_outer_leaf i q1, b22f_outer_leaf i q2,
      b22f_outer_leaf i q3, b22f_outer_leaf i q4]
    rfl
  · change b13hCoeff (b22fOuter i a b) q2 =
      (b22fRawRead i a b hf 𝟙).y2
    rw [b13h_coeff_q2]
    rw [b22f_outer_leaf i q1, b22f_outer_leaf i q2,
      b22f_outer_leaf i q3, b22f_outer_leaf i q4]
    rfl
  · change b13hCoeff (b22fOuter i a b) q3 =
      (b22fRawRead i a b hf 𝟙).y3
    rw [b13h_coeff_q3]
    rw [b22f_outer_leaf i q1, b22f_outer_leaf i q2,
      b22f_outer_leaf i q3, b22f_outer_leaf i q4]
    rfl
  · change b13hCoeff (b22fOuter i a b) q4 =
      (b22fRawRead i a b hf 𝟙).y4
    rw [b13h_coeff_q4]
    rw [b22f_outer_leaf i q1, b22f_outer_leaf i q2,
      b22f_outer_leaf i q3, b22f_outer_leaf i q4]
    rfl

def b22fPolyH : PE := vv i2

def b22fPolyUnit : PE :=
  ((PE.one + PE.one) * b22fPolyH) * ((PE.one + PE.one) * b22fPolyH)

def b22fPolyLeaf (i j : Child four) : PE :=
  ((match Child.decEq j i with
    | isTrue _ => b22fPolyUnit
    | isFalse _ => PE.zero) + -(b22fPolyH * b22fPolyH)) * vv i0 +
    (b22fPolyH * b22fPolyH) * vv i1

def b22fPolyRead (i : Child four) : Cliff.V4 PE :=
  let x1 := b22fPolyLeaf i q1
  let x2 := b22fPolyLeaf i q2
  let x3 := b22fPolyLeaf i q3
  let x4 := b22fPolyLeaf i q4
  ⟨(((PE.zero + x1) + x2) + x3) + x4,
   b22fPolyH * (x1 + x2 + -x3 + -x4),
   b22fPolyH * (x1 + -x2 + x3 + -x4),
   b22fPolyH * (x1 + -x2 + -x3 + x4)⟩

def b22fPolyT1 (i : Child four) : PE :=
  if i = q1 then b22fPolyH else if i = q2 then b22fPolyH else -b22fPolyH

def b22fPolyT2 (i : Child four) : PE :=
  if i = q1 then b22fPolyH else if i = q3 then b22fPolyH else -b22fPolyH

def b22fPolyT3 (i : Child four) : PE :=
  if i = q1 then b22fPolyH else if i = q4 then b22fPolyH else -b22fPolyH

def b22fPolyTarget (i : Child four) : Cliff.V4 PE :=
  ⟨b22fPolyUnit * vv i1,
   (b22fPolyUnit * vv i0) * b22fPolyT1 i,
   (b22fPolyUnit * vv i0) * b22fPolyT2 i,
   (b22fPolyUnit * vv i0) * b22fPolyT3 i⟩

theorem b22f_poly_cert_1 :
    Cliff.checkV (b22fPolyRead q1) (b22fPolyTarget q1) = true := by
  decide +kernel

theorem b22f_poly_cert_2 :
    Cliff.checkV (b22fPolyRead q2) (b22fPolyTarget q2) = true := by
  decide +kernel

theorem b22f_poly_cert_3 :
    Cliff.checkV (b22fPolyRead q3) (b22fPolyTarget q3) = true := by
  decide +kernel

theorem b22f_poly_cert_4 :
    Cliff.checkV (b22fPolyRead q4) (b22fPolyTarget q4) = true := by
  decide +kernel

def b22fUnit (h : QStar) : QStar :=
  ((𝟙 + 𝟙) * h) * ((𝟙 + 𝟙) * h)

theorem b22f_unit_half : b22fUnit hf = 𝟙 := by
  unfold b22fUnit
  simp only [two_hf, one_mul]

theorem b22f_raw_read_each (i : Child four) (a b : QStar) :
    b22fRawRead i a b hf 𝟙 =
      ⟨b, a * b13c_transverse_1 (LV.leaf i),
       a * b13c_transverse_2 (LV.leaf i),
       a * b13c_transverse_3 (LV.leaf i)⟩ := by
  rcases four_cases i with hi | hi | hi | hi
  · subst i
    have h := Cliff.eqV_of_check (K := QStar)
      (lookup [a, b, hf]) b22f_poly_cert_1
    change b22fRawRead q1 a b hf (b22fUnit hf) =
      ⟨b22fUnit hf * b, (b22fUnit hf * a) * hf,
       (b22fUnit hf * a) * hf, (b22fUnit hf * a) * hf⟩ at h
    rw [b22f_unit_half] at h
    simpa only [b13t_transverse_1_leaf_1, b13t_transverse_2_leaf_1,
      b13t_transverse_3_leaf_1, one_mul] using h
  · subst i
    have h := Cliff.eqV_of_check (K := QStar)
      (lookup [a, b, hf]) b22f_poly_cert_2
    change b22fRawRead q2 a b hf (b22fUnit hf) =
      ⟨b22fUnit hf * b, (b22fUnit hf * a) * hf,
       (b22fUnit hf * a) * -hf, (b22fUnit hf * a) * -hf⟩ at h
    rw [b22f_unit_half] at h
    simpa only [b13t_transverse_1_leaf_2, b13t_transverse_2_leaf_2,
      b13t_transverse_3_leaf_2, one_mul] using h
  · subst i
    have h := Cliff.eqV_of_check (K := QStar)
      (lookup [a, b, hf]) b22f_poly_cert_3
    change b22fRawRead q3 a b hf (b22fUnit hf) =
      ⟨b22fUnit hf * b, (b22fUnit hf * a) * -hf,
       (b22fUnit hf * a) * hf, (b22fUnit hf * a) * -hf⟩ at h
    rw [b22f_unit_half] at h
    simpa only [b13t_transverse_1_leaf_3, b13t_transverse_2_leaf_3,
      b13t_transverse_3_leaf_3, one_mul] using h
  · subst i
    have h := Cliff.eqV_of_check (K := QStar)
      (lookup [a, b, hf]) b22f_poly_cert_4
    change b22fRawRead q4 a b hf (b22fUnit hf) =
      ⟨b22fUnit hf * b, (b22fUnit hf * a) * -hf,
       (b22fUnit hf * a) * -hf, (b22fUnit hf * a) * hf⟩ at h
    rw [b22f_unit_half] at h
    simpa only [b13t_transverse_1_leaf_4, b13t_transverse_2_leaf_4,
      b13t_transverse_3_leaf_4, one_mul] using h

theorem b22f_frame_read_outer (i : Child four) (a b : QStar) :
    b22FrameRead (fun u =>
      a3ProjectedInc i u * a + b13c_longitudinal u * b) =
      ⟨b,
       a * b13c_transverse_1 (LV.leaf i),
       a * b13c_transverse_2 (LV.leaf i),
       a * b13c_transverse_3 (LV.leaf i)⟩ := by
  change b22FrameRead (b22fOuter i a b) = _
  rw [b22f_frame_read_raw]
  exact b22f_raw_read_each i a b

theorem b22e_actual_coordinates : b22eActualCoordinateGoal := by
  intro i v
  calc
    b22ActualResponseFrame i v =
        b22FrameRead (b22fOuter i (v.y1 * b21LorentzD1)
          (b22eTransverseReading i v)) := b22e_actual_frame_factor i v
    _ = b22eCoordinateAction i v :=
      b22f_frame_read_outer i (v.y1 * b21LorentzD1)
        (b22eTransverseReading i v)

theorem b22_actual_response_biv : b22ActualResponseBivGoal :=
  b22e_reduce_actual_bivector b22e_actual_coordinates

end PLie
end LocalStar
