import Phase3_0250.CL160NativeOutletLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling
namespace CNNA.MomentGap

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "P" => r240Powers
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => nativeOutletSurvival

def sq (x : F) : F := x*x
def four : F := (𝟙+𝟙)+(𝟙+𝟙)
def gap (r : F) (z : C) : F := sq (𝟙+ -r) + four*r*sq z.2
def rotor (b : TreeN) : C := (cl104A b,cl104Beta b)

theorem rotor_unit (b : TreeN) : r173RotationUnit (rotor b) := by
  change cl104A b*cl104A b+cl104Beta b*cl104Beta b = 𝟙
  rw [add_comm,cl104_beta_sq]

private theorem diff_norm (w : C) :
    D (csub U w) = 𝟙 + -(w.1+w.1) + D w := by
  change (𝟙+ -w.1)*(𝟙+ -w.1)+(𝟘+ -w.2)*(𝟘+ -w.2) =
    𝟙 + -(w.1+w.1) + (w.1*w.1+w.2*w.2)
  rw [zero_add]
  let X := PE.var o
  let Y := PE.var (s o)
  exact polyCheck_sound (lookup [w.1,w.2]) (show polyCheck
    ((PE.one+ -X)*(PE.one+ -X)+(-Y)*(-Y))
    (PE.one+ -(X+X)+(X*X+Y*Y)) = true from by decide +kernel)

theorem denominator_norm (r : F) (z : C) (hz : r173RotationUnit z) :
    D (momentDenominator r z) = gap r z := by
  have hu : D (csq z) = 𝟙 := r173Rotation_mul_unit _ _ hz hz
  have hs : (csq z).1 = 𝟙+ -(z.2*z.2+z.2*z.2) := by
    change z.1*z.1+z.2*z.2 = 𝟙 at hz
    change z.1*z.1+ -(z.2*z.2) = _
    rw [← hz,neg_add,← add_assoc,add_assoc (z.1*z.1),add_neg_cancel,add_zero]
  have hc : D (creal r) = r*r := c106_scalar_norm _
  rw [momentDenominator,diff_norm,r173Rotation_norm_mul,hc,hu,mul_one,creal_scale]
  change 𝟙 + -(r*(csq z).1+r*(csq z).1) + r*r = _
  rw [hs]
  let X := PE.var o
  let Y := PE.var (s o)
  let A := X*(PE.one+ -(Y+Y))
  let B := PE.one+PE.one
  exact polyCheck_sound (lookup [r,z.2*z.2]) (show polyCheck
    (PE.one+ -(A+A)+X*X)
    ((PE.one+ -X)*(PE.one+ -X)+(B+B)*X*Y) = true from by decide +kernel)

theorem moment_norm_identity (r : F) (z v : C) (hz : r173RotationUnit z)
    (hv : MomentSpec r z v) : sq (𝟙+ -r) = D v * gap r z := by
  have hh := congrArg r173RotationNorm hv
  rw [r173Rotation_norm_mul,denominator_norm r z hz,mul_comm] at hh
  exact ((c106_scalar_norm (𝟙+ -r)).symm.trans hh.symm)

theorem rotor_gap (b : TreeN) :
    gap (R b) (rotor b) = (𝟙+ -R b) * (𝟙 + ((R b+R b)+R b)) := by
  have he : sq (rotor b).2 = 𝟙+ -R b := by
    change cl104Beta b*cl104Beta b = _
    rw [cl104_beta_sq_rational,native_outlet_emission_factor]
  rw [gap,he]
  let X := PE.var o
  let B := PE.one+PE.one
  exact polyCheck_sound (lookup [R b]) (show polyCheck
    ((PE.one+ -X)*(PE.one+ -X)+(B+B)*X*(PE.one+ -X))
    ((PE.one+ -X)*(PE.one+((X+X)+X))) = true from by decide +kernel)

theorem rotor_denominator_norm (b : TreeN) :
    D (momentDenominator (R b) (rotor b)) = (𝟙+ -R b) * (𝟙 + ((R b+R b)+R b)) :=
  (denominator_norm _ _ (rotor_unit b)).trans (rotor_gap b)

private theorem cancel_pos {a x y : F} (ha : 𝟘 < a) (h : a*x = a*y) : x = y := by
  obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr ha)
  have he := congrArg (fun q : F => i*q) h
  rw [← mul_assoc,← mul_assoc,mul_comm i a,hi,one_mul,one_mul] at he
  exact he

private theorem emission_pos (b : TreeN) : 𝟘 < 𝟙+ -R b := by
  have hp := TreeR.add_lt_add_right (-(R b)) (native_outlet_survival_interval b).2
  rwa [add_neg_cancel] at hp

theorem rotor_moment (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) :
    𝟙+ -R b = D v * (𝟙 + ((R b+R b)+R b)) := by
  have hh := moment_norm_identity _ _ _ (rotor_unit b) hv
  rw [rotor_gap,← mul_assoc,mul_comm (D v),mul_assoc] at hh
  exact cancel_pos (emission_pos b) hh

theorem finite_norm_identity (r : F) (z : C) (n : TreeN) (hz : r173RotationUnit z) :
    gap r z * D (outletFiniteMoment r z n) = sq (𝟙+ -r) * gap (cl104Pow r n) (P z n) := by
  have hh := congrArg r173RotationNorm (outlet_finite_moment_factor r z n)
  have he : P (M (creal r) (csq z)) n = M (creal (cl104Pow r n)) (csq (P z n)) := by
    rw [power_mul,power_real,csq,power_mul]
    rfl
  rw [r173Rotation_norm_mul,r173Rotation_norm_mul,he] at hh
  have hc : D (creal (𝟙+ -r)) = sq (𝟙+ -r) := c106_scalar_norm _
  rw [← denominator_norm _ _ hz,← denominator_norm _ _ (power_unit _ hz n),← hc]
  exact hh

private theorem four_pos : (𝟘 : F) < four := by
  have ht := TreeR.ofQ_lt_ofQ c109_two_pos
  rw [ofQ_zero,ofQ_add,ofQ_one] at ht
  have ha := TreeR.add_lt_add_right (𝟙+𝟙) ht
  rw [zero_add] at ha
  exact TreeR.lt_trans ht ha

theorem moment_norm_strict (r : F) (z v : C) (hr : 𝟘 < r) (hr1 : r < 𝟙)
    (hz : r173RotationUnit z) (hs : 𝟘 < sq z.2)
    (hv : MomentSpec r z v) : D v < 𝟙 := by
  have ha := TreeR.mul_pos (TreeR.mul_pos four_pos hr) hs
  have he := moment_norm_identity r z v hz hv
  have hg := (denominator_lower r z (TreeR.le_of_lt hr) hr1 hz).2
  rw [denominator_norm r z hz] at hg
  have hh : (𝟘 : F) < (𝟙+ -D v)*gap r z := by
    rw [right_distrib,one_mul,neg_mul,← he,gap,add_comm (sq _),add_assoc,add_neg_cancel,add_zero]
    exact ha
  have hi := c109_pos_of_mul_pos hg hh
  rw [TreeR.lt_def,neg_zero,add_zero] at hi
  exact hi

theorem rotor_moment_strict (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) :
    D v < 𝟙 := by
  obtain ⟨hl,hu⟩ := native_outlet_survival_interval b
  apply moment_norm_strict _ _ _ hl hu (rotor_unit b) _ hv
  change 𝟘 < cl104Beta b*cl104Beta b
  rw [cl104_beta_sq_rational,← native_outlet_emission_factor]
  exact emission_pos b

theorem gap_le (r : F) (z : C) (hr : 𝟘 ≤ r) (hz : r173RotationUnit z) :
    gap r z ≤ sq (𝟙+r) := by
  have ht : gap r z + four*r*sq z.1 = sq (𝟙+r) := by
    have hu : sq z.2 + sq z.1 = 𝟙 := (add_comm _ _).trans hz
    rw [gap,add_assoc,← left_distrib,hu,mul_one]
    let X := PE.var o
    let B := PE.one+PE.one
    exact polyCheck_sound (lookup [r]) (show polyCheck
      ((PE.one+ -X)*(PE.one+ -X)+(B+B)*X)
      ((PE.one+X)*(PE.one+X)) = true from by decide +kernel)
  have hn := c109_mul_nonneg (c109_mul_nonneg (TreeR.le_of_lt four_pos) hr)
    (c109_mul_self_nonneg z.1)
  have hh := TreeR.add_le_add_left (gap r z) hn
  rw [add_zero] at hh
  rw [← ht]
  exact hh

private theorem power_nonneg (r : F) (hr : 𝟘 ≤ r) (n : TreeN) :
    𝟘 ≤ cl104Pow r n := by
  induction n with
  | nil => exact TreeR.le_of_lt TreeR.zero_lt_one
  | cons d n ih =>
    cases d
    exact c109_mul_nonneg hr ih

theorem finite_norm_bound (r : F) (z : C) (n : TreeN) (hr : 𝟘 ≤ r)
    (hz : r173RotationUnit z) :
    gap r z * D (outletFiniteMoment r z n) ≤ sq (𝟙+ -r) * sq (𝟙+cl104Pow r n) := by
  rw [finite_norm_identity r z n hz]
  exact TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg _)
    (gap_le _ _ (power_nonneg r hr n) (power_unit _ hz n))

theorem rotor_finite_norm_identity (b n : TreeN) :
    (𝟙+((R b+R b)+R b)) * D (outletFiniteMoment (R b) (rotor b) n) =
    (𝟙+ -R b) * gap (cl104Pow (R b) n) (P (rotor b) n) := by
  have hh := finite_norm_identity (R b) (rotor b) n (rotor_unit b)
  rw [rotor_gap,sq,mul_assoc,mul_assoc] at hh
  exact cancel_pos (emission_pos b) hh

theorem rotor_finite_norm_bound (b n : TreeN) :
    (𝟙+((R b+R b)+R b)) * D (outletFiniteMoment (R b) (rotor b) n) ≤
    (𝟙+ -R b) * sq (𝟙+cl104Pow (R b) n) := by
  rw [rotor_finite_norm_identity]
  exact TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (emission_pos b))
    (gap_le _ _ (power_nonneg _ (TreeR.le_of_lt (native_outlet_survival_interval b).1) n)
      (power_unit _ (rotor_unit b) n))

private theorem tail_le_one (b n : TreeN) : cl104Pow (R b) n ≤ 𝟙 := by
  obtain ⟨hl,hu⟩ := native_outlet_survival_interval b
  induction n with
  | nil => exact TreeR.le_refl _
  | cons d n ih =>
    cases d
    have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hl) ih
    rw [mul_one] at hh
    exact TreeR.le_trans hh (TreeR.le_of_lt hu)

theorem rotor_uniform_bound (b n : TreeN) :
    (𝟙+((R b+R b)+R b)) * D (outletFiniteMoment (R b) (rotor b) n) ≤
    (𝟙+ -R b) * four := by
  have hn := power_nonneg (R b) (TreeR.le_of_lt (native_outlet_survival_interval b).1) n
  have ht := TreeR.add_le_add_left (𝟙 : F) (tail_le_one b n)
  have hc := c109_sq_le_sq (c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) hn) ht
  have hf : (𝟙+𝟙 : F)*(𝟙+𝟙) = four := by
    rw [right_distrib,one_mul]
    rfl
  rw [hf] at hc
  exact TreeR.le_trans (rotor_finite_norm_bound b n)
    (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (emission_pos b)) hc)

theorem rotor_uniform_simple (b n : TreeN) :
    D (outletFiniteMoment (R b) (rotor b) n) ≤ (𝟙+ -R b) * four := by
  let v := outletFiniteMoment (R b) (rotor b) n
  have hn : 𝟘 ≤ D v := c109_add_nonneg (c109_mul_self_nonneg v.1) (c109_mul_self_nonneg v.2)
  have hr := TreeR.le_of_lt (native_outlet_survival_interval b).1
  have ha := TreeR.add_le_add_left (𝟙 : F) (c109_add_nonneg (c109_add_nonneg hr hr) hr)
  have hh := TreeR.mul_le_mul_of_nonneg_left hn ha
  rw [add_zero,mul_one,mul_comm (D v)] at hh
  exact TreeR.le_trans hh (rotor_uniform_bound b n)

end CNNA.MomentGap
