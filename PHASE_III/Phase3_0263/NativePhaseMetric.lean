import Phase3_0250.CL160NativeSamplingMoment
import ConsolidatedR87.MetricComplexRoot

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling
namespace CNNA.NativePhaseMetric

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

def count (n : TreeN) : F := ofQ (natCast (K := QStar) n)
def dist (x y : C) : F := B (D x y)
def scale (t : F) (z : C) : C := (t*z.1,t*z.2)

theorem count_zero : count o = 𝟘 := ofQ_zero
theorem count_succ (n : TreeN) : count (s n) = 𝟙 + count n := by
  change ofQ (𝟙 + natCast (K := QStar) n) = _
  rw [ofQ_add,ofQ_one]
  rfl
theorem count_nonneg (n : TreeN) : 𝟘 ≤ count n := by
  rw [← ofQ_zero]
  exact ofQ_le_ofQ (TOField.natCast_nonneg _)

theorem norm_nonneg (z : C) : 𝟘 ≤ r173RotationNorm z := by
  unfold r173RotationNorm
  exact TreeR.add_le_add (omegaReal_square_nonneg z.1) (omegaReal_square_nonneg z.2)

theorem mod_mul (z w : C) : B (M z w) = B z * B w := by
  unfold r86D_complexModulus
  rw [r173Rotation_norm_mul,r85D_sqrt_mul _ _ (norm_nonneg z) (norm_nonneg w)]

theorem mod_unit (z : C) (h : r173RotationUnit z) : B z = 𝟙 := by
  change r173RotationNorm z = 𝟙 at h
  unfold r86D_complexModulus
  rw [h]
  exact (r84C_sqrtR_unique 𝟙 𝟙 (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one) (mul_one _)).symm

theorem mod_inv (z : C) : B (r173RotationInv z) = B z := by
  unfold r86D_complexModulus r173RotationNorm r173RotationInv
  rw [neg_mul,mul_neg,neg_neg]

theorem mod_neg (z : C) : B (cneg z) = B z := by
  unfold r86D_complexModulus r173RotationNorm cneg
  rw [neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg]

theorem mod_zero : B czero = 𝟘 := by
  unfold r86D_complexModulus r173RotationNorm czero
  rw [zero_mul,zero_add]
  exact (r84C_sqrtR_unique 𝟘 𝟘 (TreeR.le_refl _) (TreeR.le_refl _) (zero_mul _)).symm

theorem mod_scale (t : F) (z : C) (ht : 𝟘 ≤ t) : B (scale t z) = t*B z := by
  have h : scale t z = M (creal t) z := by
    apply Prod.ext
    · change t*z.1 = t*z.1 + -(𝟘*z.2)
      rw [zero_mul,neg_zero,add_zero]
    · change t*z.2 = 𝟘*z.1+t*z.2
      rw [zero_mul,zero_add]
  rw [h,mod_mul]
  have he : B (creal t) = t := by
    apply Eq.symm
    apply r84C_sqrtR_unique _ _ (norm_nonneg _) ht
    unfold r173RotationNorm creal
    rw [zero_mul,add_zero]
  rw [he]

theorem dot_bound (z w : C) : z.1*w.1+z.2*w.2 ≤ B z*B w := by
  have h := TreeR.le_trans (le_absR (M z (r173RotationInv w)).1) (r87C_absRe_le_modulus (M z (r173RotationInv w)))
  rw [mod_mul,mod_inv] at h
  change z.1*w.1 + -(z.2*(-w.2)) ≤ B z*B w at h
  rw [mul_neg,neg_neg] at h
  exact h

theorem mod_add (z w : C) : B (A z w) ≤ B z+B w := by
  apply r67C_le_of_sq_le _ _ (c109_add_nonneg (r86D_complexModulus_nonneg z) (r86D_complexModulus_nonneg w))
  rw [r86D_complexModulus_square]
  have h : r173RotationNorm (A z w) = (r173RotationNorm z + (z.1*w.1+z.2*w.2)) + ((z.1*w.1+z.2*w.2)+r173RotationNorm w) := by
    unfold r173RotationNorm c106Add
    let a := PE.var o
    let b := PE.var (s o)
    let c := PE.var (s (s o))
    let d := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [z.1,z.2,w.1,w.2]) (show polyCheck ((a+c)*(a+c)+(b+d)*(b+d)) ((a*a+b*b+(a*c+b*d))+((a*c+b*d)+(c*c+d*d))) = true from by decide +kernel)
  rw [h,← r86D_complexModulus_square z,← r86D_complexModulus_square w,← r85D_addSquare]
  exact TreeR.add_le_add (TreeR.add_le_add_left _ (dot_bound z w)) (TreeR.add_le_add_right _ (dot_bound z w))

theorem dist_nonneg (z w : C) : 𝟘 ≤ dist z w := r86D_complexModulus_nonneg _

theorem diff_chain (x y z : C) : D x z = A (D x y) (D y z) := by
  apply Prod.ext
  · exact r87C_idChain x.1 y.1 z.1
  · exact r87C_idChain x.2 y.2 z.2

theorem dist_triangle (x y z : C) : dist x z ≤ dist x y+dist y z := by
  unfold dist
  rw [diff_chain x y z]
  exact mod_add _ _

theorem dist_self (x : C) : dist x x = 𝟘 := by
  unfold dist c106Diff
  rw [add_neg_cancel,add_neg_cancel]
  exact mod_zero

theorem dist_symm (x y : C) : dist x y = dist y x := by
  have h : D y x = cneg (D x y) := by
    apply Prod.ext
    · exact (r87C_idNegSub x.1 y.1).symm
    · exact (r87C_idNegSub x.2 y.2).symm
  unfold dist
  rw [h,mod_neg]

theorem mul_diff (a b c : C) : D (M a b) (M a c) = M a (D b c) := by
  apply Prod.ext
  · change (a.1*b.1 + -(a.2*b.2)) + -(a.1*c.1 + -(a.2*c.2)) = a.1*(b.1+ -c.1)+ -(a.2*(b.2+ -c.2))
    rw [left_distrib,left_distrib,mul_neg,mul_neg,neg_add,neg_add,neg_neg,add_add_add_comm]
  · change (a.2*b.1+a.1*b.2)+ -(a.2*c.1+a.1*c.2) = a.2*(b.1+ -c.1)+a.1*(b.2+ -c.2)
    rw [left_distrib,left_distrib,mul_neg,mul_neg,neg_add,add_add_add_comm]

theorem dist_mul_left (a b c : C) (ha : r173RotationUnit a) : dist (M a b) (M a c) = dist b c := by
  unfold dist
  rw [mul_diff,mod_mul,mod_unit a ha,one_mul]

theorem dist_mul_right (a b c : C) (hc : r173RotationUnit c) : dist (M a c) (M b c) = dist a b := by
  rw [r173Rotation_mul_comm a c,r173Rotation_mul_comm b c,dist_mul_left c a b hc]

theorem power_add (z : C) (n m : TreeN) : P z (n+m) = M (P z n) (P z m) := by
  induction m with
  | nil =>
    change P z (n+o) = M (P z n) U
    rw [TreeN.add_zero,r173Rotation_mul_one]
  | cons h m ih =>
    cases h
    change P z (n+s m) = M (P z n) (P z (s m))
    rw [TreeN.add_succ,r240_power_succ,ih,r240_power_succ,← r173Rotation_mul_assoc,r173Rotation_mul_comm z (P z n),r173Rotation_mul_assoc]

theorem power_pow (z : C) (n m : TreeN) : P z (n*m) = P (P z n) m := by
  induction m with
  | nil =>
    change P z (n*o) = U
    rw [TreeN.mul_zero]
    rfl
  | cons h m ih =>
    cases h
    change P z (n*s m) = P (P z n) (s m)
    rw [TreeN.mul_succ,power_add,ih,r240_power_succ]

theorem power_one (n : TreeN) : P U n = U := by
  induction n with
  | nil => rfl
  | cons h n ih =>
    cases h
    change M U (P U n) = U
    rw [ih,r173Rotation_mul_one]

theorem power_dist (x y : C) (hx : r173RotationUnit x) (hy : r173RotationUnit y) (n : TreeN) :
    dist (P x n) (P y n) ≤ count n*dist x y := by
  induction n with
  | nil =>
    change dist U U ≤ count o*dist x y
    rw [dist_self,count_zero,zero_mul]
    exact TreeR.le_refl _
  | cons j n ih =>
    cases j
    change dist (M x (P x n)) (M y (P y n)) ≤ count (s n)*dist x y
    apply TreeR.le_trans (dist_triangle _ (M y (P x n)) _)
    rw [dist_mul_right x y (P x n) (power_unit x hx n),dist_mul_left y (P x n) (P y n) hy,count_succ,right_distrib,one_mul]
    exact TreeR.add_le_add_left _ ih

theorem power_step (z : C) (hz : r173RotationUnit z) (n : TreeN) :
    dist (P z n) U ≤ count n*dist z U := by
  have h := power_dist z U hz r173Rotation_one_unit n
  rw [power_one] at h
  exact h

theorem re_le (x y : C) : x.1 ≤ y.1+dist x y := by
  have h := le_of_absR_sub_le (x:=x.1) (y:=y.1) (e:=dist x y) (r87C_absRe_le_modulus (D x y))
  rw [add_comm] at h
  exact h

theorem re_ge (x y : C) : y.1 ≤ x.1+dist x y := by
  rw [dist_symm]
  exact re_le y x

end CNNA.NativePhaseMetric
