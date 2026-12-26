import Phase3_0263.NativePhaseLinear
import Phase3_0028.CircleParameter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.NativePhaseMetric CNNA.NativePhaseLinear
namespace CNNA.NativePhaseCayley

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "P" => r240Powers
local notation "A" => c106Add
local notation "D" => c106Diff
local notation "B" => r86D_complexModulus
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "t" => omegaRealTwo
local notation "h" => c109Half

def chart (a : F) : C := (p3abCircleD a,-p3abCircleA a)
def phase (a : F) : C := chart (a*h)

theorem chart_unit (a : F) : r173RotationUnit (chart a) := by
  unfold r173RotationUnit r173RotationNorm chart
  rw [neg_mul,mul_neg,neg_neg,add_comm]
  exact p3ab_circle_unit a

theorem phase_unit (a : F) : r173RotationUnit (phase a) := chart_unit _

theorem chart_re (a : F) : (chart a).1+ -𝟙 = -(a*(chart a).2) := by
  have hi := p3ab_circle_inv_law a
  change (𝟙+ -(a*a))*p3abCircleInv a+ -𝟙 = -(a*(-(-(a+a)*p3abCircleInv a)))
  rw [neg_mul,neg_neg]
  have he : (𝟙+ -(a*a))*p3abCircleInv a+ -𝟙 = (𝟙+ -(a*a))*p3abCircleInv a+ -((𝟙+a*a)*p3abCircleInv a) := by rw [hi]
  rw [he]
  let x := PE.var o
  let y := PE.var (s o)
  exact polyCheck_sound (lookup [a,p3abCircleInv a]) (show polyCheck ((PE.one+ -(x*x))*y+ -((PE.one+x*x)*y)) (-(x*((x+x)*y))) = true from by decide +kernel)

theorem chart_im (a : F) : (chart a).2 = a*((chart a).1+𝟙) := by
  have hi := p3ab_circle_inv_law a
  change -(-(a+a)*p3abCircleInv a) = a*((𝟙+ -(a*a))*p3abCircleInv a+𝟙)
  rw [neg_mul,neg_neg]
  have he : a*((𝟙+ -(a*a))*p3abCircleInv a+𝟙) = a*((𝟙+ -(a*a))*p3abCircleInv a+(𝟙+a*a)*p3abCircleInv a) := by rw [hi]
  rw [he]
  let x := PE.var o
  let y := PE.var (s o)
  exact polyCheck_sound (lookup [a,p3abCircleInv a]) (show polyCheck ((x+x)*y) (x*((PE.one+ -(x*x))*y+(PE.one+x*x)*y)) = true from by decide +kernel)

theorem chart_chord (a : F) : D (chart a) U = M (imag a) (A (chart a) U) := by
  apply Prod.ext
  · change (chart a).1+ -𝟙 = 𝟘*((chart a).1+𝟙)+ -(a*((chart a).2+𝟘))
    rw [zero_mul,add_zero,zero_add,chart_re]
  · change (chart a).2+ -𝟘 = a*((chart a).1+𝟙)+𝟘*((chart a).2+𝟘)
    rw [neg_zero,add_zero,zero_mul,add_zero,chart_im]

theorem chart_defect (a : F) : D (chart a) (tangent (a+a)) = M (imag a) (D (chart a) U) := by
  apply Prod.ext
  · change (chart a).1+ -𝟙 = 𝟘*((chart a).1+ -𝟙)+ -(a*((chart a).2+ -𝟘))
    rw [zero_mul,neg_zero,add_zero,zero_add,chart_re]
  · change (chart a).2+ -(a+a) = a*((chart a).1+ -𝟙)+𝟘*((chart a).2+ -𝟘)
    rw [zero_mul,add_zero,chart_im,left_distrib,left_distrib,mul_one,mul_neg,neg_add]
    rw [add_assoc,show a + (-a + -a) = -a from by rw [← add_assoc,add_neg_cancel,zero_add],mul_one]

theorem h_nonneg : 𝟘 ≤ h := by
  change (𝟘 : F) ≤ ofQ (eps (K := QStar) TreeN.one)
  rw [← ofQ_zero]
  exact ofQ_le_ofQ (eps_nonneg _)

theorem h_le_one : h ≤ 𝟙 := by
  have hh := TreeR.add_le_add_left h h_nonneg
  rw [add_zero,c109_half_double] at hh
  exact hh

theorem h_double (a : F) : a*h+a*h=a := by rw [← left_distrib,c109_half_double,mul_one]

theorem chart_dist (a : F) (ha : 𝟘 ≤ a) : dist (chart a) U ≤ a+a := by
  unfold NativePhaseMetric.dist
  rw [chart_chord,mod_mul,mod_imag,absR_of_nonneg ha]
  have he := mod_add (chart a) U
  rw [mod_unit _ (chart_unit a),mod_unit _ r173Rotation_one_unit] at he
  have hh := TreeR.mul_le_mul_of_nonneg_left ha he
  rw [left_distrib,mul_one] at hh
  exact hh

theorem phase_dist (a : F) (ha : 𝟘 ≤ a) : dist (phase a) U ≤ a := by
  have h1 := chart_dist (a*h) (c109_mul_nonneg ha h_nonneg)
  rw [h_double] at h1
  exact h1

theorem phase_defect (a : F) (ha : 𝟘 ≤ a) : dist (phase a) (tangent a) ≤ a*a := by
  have he : a*h ≤ a := by
    have hh := TreeR.mul_le_mul_of_nonneg_left ha h_le_one
    rw [mul_one] at hh
    exact hh
  have h1 : dist (phase a) (tangent a) = (a*h)*dist (phase a) U := by
    have heq := chart_defect (a*h)
    rw [h_double] at heq
    unfold NativePhaseMetric.dist phase
    rw [heq,mod_mul,mod_imag,absR_of_nonneg (c109_mul_nonneg ha h_nonneg)]
  rw [h1]
  exact TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (c109_mul_nonneg ha h_nonneg) (phase_dist a ha))
    (by rw [mul_comm (a*h) a]; exact TreeR.mul_le_mul_of_nonneg_left ha he)

theorem count_one_le (n : TreeN) : 𝟙 ≤ count (s n) := by
  rw [count_succ]
  have hh := TreeR.add_le_add_left 𝟙 (count_nonneg n)
  rw [add_zero] at hh
  exact hh

theorem count_le_square (n : TreeN) : count n ≤ count n*count n := by
  cases n with
  | nil =>
    change count o ≤ count o*count o
    rw [count_zero,zero_mul]
    exact TreeR.le_refl _
  | cons j n =>
    cases j
    change count (s n) ≤ count (s n)*count (s n)
    have he := TreeR.mul_le_mul_of_nonneg_left (count_nonneg (s n)) (count_one_le n)
    rw [mul_one] at he
    exact he

theorem power_phase_error (a : F) (ha : 𝟘 ≤ a) (n : TreeN) :
    dist (P (phase a) n) (tangent (count n*a)) ≤ t*((count n*a)*(count n*a)) := by
  have he := power_tangent_error (phase a) (phase_unit a) a n
  have hd := phase_dist a ha
  have hsq := r84C_mul_nonneg (count_nonneg n) (count_nonneg n)
  have hh : dist (phase a) U*dist (phase a) U ≤ a*a := by
    have h1 := TreeR.mul_le_mul_of_nonneg_left (dist_nonneg (phase a) U) hd
    have h2 := TreeR.mul_le_mul_of_nonneg_left ha hd
    rw [mul_comm (dist (phase a) U) a] at h1
    exact TreeR.le_trans h1 h2
  have hc := TreeR.mul_le_mul_of_nonneg_left hsq hh
  have hf := TreeR.mul_le_mul_of_nonneg_left (count_nonneg n) (phase_defect a ha)
  have hg := TreeR.add_le_add hc hf
  apply TreeR.le_trans he
  apply TreeR.le_trans hg
  change (count n*count n)*(a*a)+count n*(a*a) ≤ (𝟙+𝟙)*((count n*a)*(count n*a))
  rw [right_distrib,one_mul,← r84C_idP]
  apply TreeR.add_le_add_left
  rw [mul_comm (count n) (a*a),mul_comm (count n*count n) (a*a)]
  exact TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg a) (count_le_square n)

end CNNA.NativePhaseCayley
