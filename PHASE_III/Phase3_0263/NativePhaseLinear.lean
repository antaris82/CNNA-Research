import Phase3_0263.NativePhaseMetric

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.NativePhaseMetric
namespace CNNA.NativePhaseLinear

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

def linear (z : C) (n : TreeN) : C := A U (scale (count n) (D z U))
def imag (a : F) : C := (𝟘,a)
def tangent (a : F) : C := (𝟙,a)

theorem diff_shift (x y z : C) : D (A x z) (A y z) = D x y := by
  apply Prod.ext
  · change x.1+z.1 + -(y.1+z.1) = x.1+ -y.1
    rw [neg_add,add_add_add_comm,add_neg_cancel,add_zero]
  · change x.2+z.2 + -(y.2+z.2) = x.2+ -y.2
    rw [neg_add,add_add_add_comm,add_neg_cancel,add_zero]

theorem diff_scale (a : F) (z w : C) : D (scale a z) (scale a w) = scale a (D z w) := by
  apply Prod.ext
  · change a*z.1 + -(a*w.1) = a*(z.1+ -w.1)
    rw [left_distrib,mul_neg]
  · change a*z.2 + -(a*w.2) = a*(z.2+ -w.2)
    rw [left_distrib,mul_neg]

theorem dist_scale (a : F) (z w : C) (ha : 𝟘 ≤ a) : dist (scale a z) (scale a w) = a*dist z w := by
  unfold NativePhaseMetric.dist
  rw [diff_scale,mod_scale _ _ ha]

theorem add_commC (x y : C) : A x y = A y x := by
  apply Prod.ext
  · exact add_comm x.1 y.1
  · exact add_comm x.2 y.2

theorem dist_shift (x y z : C) : dist (A z x) (A z y) = dist x y := by
  rw [add_commC z x,add_commC z y]
  unfold NativePhaseMetric.dist
  rw [diff_shift]

theorem mod_imag (a : F) : B (imag a) = absR a := by
  unfold r86D_complexModulus r173RotationNorm imag
  rw [zero_mul,zero_add,r85D_sqrt_square_absR]

theorem tangent_dist (a b : F) : dist (tangent a) (tangent b) = absR (a+ -b) := by
  unfold NativePhaseMetric.dist c106Diff tangent
  rw [add_neg_cancel]
  exact mod_imag _

theorem tangent_scale (a b : F) : A U (scale a (imag b)) = tangent (a*b) := by
  apply Prod.ext
  · change 𝟙+a*𝟘 = 𝟙
    rw [mul_zero,add_zero]
  · change 𝟘+a*b = a*b
    rw [zero_add]

theorem tangent_linear_dist (z : C) (a : F) (n : TreeN) :
    dist (linear z n) (tangent (count n*a)) = count n*dist z (tangent a) := by
  rw [← tangent_scale]
  unfold linear
  rw [dist_shift,dist_scale _ _ _ (count_nonneg _)]
  have he : D (D z U) (imag a) = D z (tangent a) := by
    apply Prod.ext
    · change z.1+ -𝟙 + -𝟘 = z.1+ -𝟙
      rw [neg_zero,add_zero]
    · change z.2+ -𝟘 + -a = z.2+ -a
      rw [neg_zero,add_zero]
  unfold NativePhaseMetric.dist
  rw [he]

theorem linear_error_identity (z v : C) (n : TreeN) :
    D (M z v) (linear z (s n)) = A (D v (linear z n)) (M (D z U) (D v U)) := by
  unfold linear
  rw [count_succ]
  apply Prod.ext
  · change z.1*v.1+ -(z.2*v.2) + -(𝟙+(𝟙+count n)*(z.1+ -𝟙)) = (v.1+ -(𝟙+count n*(z.1+ -𝟙))) + ((z.1+ -𝟙)*(v.1+ -𝟙)+ -((z.2+ -𝟘)*(v.2+ -𝟘)))
    let a := PE.var o
    let b := PE.var (s o)
    let x := PE.var (s (s o))
    let y := PE.var (s (s (s o)))
    let k := PE.var (s (s (s (s o))))
    exact polyCheck_sound (lookup [z.1,z.2,v.1,v.2,count n]) (show polyCheck (a*x + -(b*y) + -(PE.one+(PE.one+k)*(a+ -PE.one))) (x+ -(PE.one+k*(a+ -PE.one)) + ((a+ -PE.one)*(x+ -PE.one)+ -((b+ -PE.zero)*(y+ -PE.zero)))) = true from by decide +kernel)
  · change z.2*v.1+z.1*v.2 + -(𝟘+(𝟙+count n)*(z.2+ -𝟘)) = (v.2+ -(𝟘+count n*(z.2+ -𝟘))) + ((z.2+ -𝟘)*(v.1+ -𝟙)+(z.1+ -𝟙)*(v.2+ -𝟘))
    let a := PE.var o
    let b := PE.var (s o)
    let x := PE.var (s (s o))
    let y := PE.var (s (s (s o)))
    let k := PE.var (s (s (s (s o))))
    exact polyCheck_sound (lookup [z.1,z.2,v.1,v.2,count n]) (show polyCheck (b*x+a*y + -(PE.zero+(PE.one+k)*(b+ -PE.zero))) (y+ -(PE.zero+k*(b+ -PE.zero)) + ((b+ -PE.zero)*(x+ -PE.one)+(a+ -PE.one)*(y+ -PE.zero))) = true from by decide +kernel)

theorem count_square_step (n : TreeN) : count n*count n+count n ≤ count (s n)*count (s n) := by
  rw [count_succ]
  have he : (𝟙+count n)*(𝟙+count n) = (count n*count n+count n)+(𝟙+count n) := by
    let k := PE.var o
    exact polyCheck_sound (lookup [count n]) (show polyCheck ((PE.one+k)*(PE.one+k)) (k*k+k+(PE.one+k)) = true from by decide +kernel)
  rw [he]
  have h := TreeR.add_le_add_left (count n*count n+count n) (c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) (count_nonneg n))
  rw [add_zero] at h
  exact h

theorem power_linear_error (z : C) (hz : r173RotationUnit z) (n : TreeN) :
    dist (P z n) (linear z n) ≤ (count n*count n)*(dist z U*dist z U) := by
  induction n with
  | nil =>
    have he : linear z o = U := by
      unfold linear
      rw [count_zero]
      apply Prod.ext
      · change 𝟙+𝟘*(z.1 + -𝟙) = 𝟙
        rw [zero_mul,add_zero]
      · change 𝟘+𝟘*(z.2+ -𝟘) = 𝟘
        rw [zero_mul,add_zero]
    change dist U (linear z o) ≤ (count o*count o)*(dist z U*dist z U)
    rw [he,dist_self,count_zero,zero_mul,zero_mul]
    exact TreeR.le_refl _
  | cons j n ih =>
    cases j
    change dist (M z (P z n)) (linear z (s n)) ≤ (count (s n)*count (s n))*(dist z U*dist z U)
    unfold NativePhaseMetric.dist at *
    rw [linear_error_identity]
    apply TreeR.le_trans (mod_add _ _)
    rw [mod_mul]
    have h := TreeR.mul_le_mul_of_nonneg_left (r86D_complexModulus_nonneg (D z U)) (power_step z hz n)
    change B (D z U)*B (D (P z n) U) ≤ B (D z U)*(count n*B (D z U)) at h
    rw [mul_left_comm] at h
    have hb := TreeR.add_le_add ih h
    rw [← right_distrib] at hb
    apply TreeR.le_trans hb
    rw [mul_comm (count n*count n+count n),mul_comm (count (s n)*count (s n))]
    exact TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg _) (count_square_step n)

theorem power_tangent_error (z : C) (hz : r173RotationUnit z) (a : F) (n : TreeN) :
    dist (P z n) (tangent (count n*a)) ≤ (count n*count n)*(dist z U*dist z U)+count n*dist z (tangent a) := by
  apply TreeR.le_trans (dist_triangle _ (linear z n) _)
  rw [tangent_linear_dist]
  exact TreeR.add_le_add (power_linear_error z hz n) (TreeR.le_refl _)

end CNNA.NativePhaseLinear
