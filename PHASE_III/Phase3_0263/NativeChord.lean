import Phase3_0263.NativePhaseTransfer
import Phase3_0263.FixedPhaseRotor

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.NativePhaseMetric CNNA.NativePhaseLinear CNNA.NativePhaseCayley CNNA.NativePhaseCompare CNNA.NativePhaseLimit CNNA.NativePhaseTransfer
namespace LocalStar.Rootless.NativeChord
open FixedPhaseRotor StarCompression EdgeReturn FixedEdgeEntryLimit FixedEdgePhaseLimit
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "D" => c106Diff
local notation "A" => c106Add
local notation "B" => r86D_complexModulus
local notation "t" => omegaRealTwo
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "E" => (fun j => ofQ (eps (K := QStar) j))

def chord (z : C) : F := dist z U
theorem chord_nonneg (z : C) : 𝟘 ≤ chord z := dist_nonneg _ _
theorem chord_square (z : C) (hz : r173RotationUnit z) : chord z*chord z = t*(𝟙 + -z.1) := by
  unfold chord CNNA.NativePhaseMetric.dist
  rw [r86D_complexModulus_square]
  change r173RotationNorm z = 𝟙 at hz
  have he : r173RotationNorm (D z U) = r173RotationNorm z + (𝟙 + -(t*z.1)) := by
    change (z.1+ -𝟙)*(z.1+ -𝟙)+(z.2+ -𝟘)*(z.2+ -𝟘) = z.1*z.1+z.2*z.2+(𝟙 + -((𝟙+𝟙)*z.1))
    let a := PE.var o
    let b := PE.var (s o)
    exact polyCheck_sound (lookup [z.1,z.2]) (show polyCheck ((a + -PE.one)*(a + -PE.one)+(b + -PE.zero)*(b + -PE.zero)) (a*a+b*b+(PE.one + -((PE.one+PE.one)*a))) = true from by decide +kernel)
  rw [he,hz]
  unfold omegaRealTwo
  let a := PE.var o
  exact polyCheck_sound (lookup [z.1]) (show polyCheck (PE.one+(PE.one + -((PE.one+PE.one)*a))) ((PE.one+PE.one)*(PE.one + -a)) = true from by decide +kernel)
theorem mod_real (a : F) : B (creal a) = absR a := by
  unfold r86D_complexModulus r173RotationNorm creal
  rw [zero_mul,add_zero]
  exact r85D_sqrt_square_absR a
theorem mod_imaginary (a : F) : B (imag a) = absR a := by
  unfold r86D_complexModulus r173RotationNorm imag
  rw [zero_mul,zero_add]
  exact r85D_sqrt_square_absR a
theorem mod_coord (a b : F) : B (a,b) ≤ absR a+absR b := by
  have h : (a,b) = A (creal a) (imag b) := by
    apply Prod.ext
    · change a = a+𝟘
      rw [add_zero]
    · change b = 𝟘+b
      rw [zero_add]
  rw [h,← mod_real,← mod_imaginary]
  exact mod_add _ _
theorem chord_defect (z : C) (hz : r173RotationUnit z) (hi : 𝟘 ≤ z.2) :
    dist z (tangent (chord z)) ≤ chord z*chord z := by
  let d := chord z
  have hr := (unit_coord_bounds z hz).1
  have hgap := c109_sub_nonneg_of_le hr
  have hdiff : D z U = (z.1+ -𝟙,z.2) := by
    apply Prod.ext
    · rfl
    · change z.2+ -𝟘 = z.2
      rw [neg_zero,add_zero]
  have h1 : z.2 ≤ d := by
    apply r67C_le_of_sq_le _ _ (chord_nonneg _)
    change z.2*z.2 ≤ B (D z U)*B (D z U)
    rw [r86D_complexModulus_square,hdiff]
    change z.2*z.2 ≤ (z.1+ -𝟙)*(z.1+ -𝟙)+z.2*z.2
    have hh := TreeR.add_le_add_right (z.2*z.2) (c109_mul_self_nonneg (z.1+ -𝟙))
    rw [zero_add] at hh
    exact hh
  have h2 : d ≤ (𝟙 + -z.1)+z.2 := by
    change B (D z U) ≤ _
    rw [hdiff]
    have h := mod_coord (z.1+ -𝟙) z.2
    rw [absR_sub_comm,absR_of_nonneg hgap,absR_of_nonneg hi] at h
    exact h
  have h3 : absR (z.2+ -d) ≤ 𝟙 + -z.1 := by
    rw [absR_sub_comm,absR_of_nonneg (c109_sub_nonneg_of_le h1)]
    exact real_sub_le_of_le_add h2
  have h4 : D z (tangent d) = (z.1+ -𝟙,z.2+ -d) := rfl
  change B (D z (tangent d)) ≤ d*d
  rw [h4,chord_square z hz]
  have h := mod_coord (z.1+ -𝟙) (z.2+ -d)
  rw [absR_sub_comm (z.1) 𝟙,absR_of_nonneg hgap] at h
  apply TreeR.le_trans h
  unfold omegaRealTwo
  rw [right_distrib,one_mul]
  exact TreeR.add_le_add_left _ h3
end LocalStar.Rootless.NativeChord
