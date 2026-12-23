import Peak

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.MirrorVisibility CNNA.Aperture CNNA.Orientation CNNA.Peak
namespace CNNA.OneStepVisibility

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => nativeOutletSurvival

theorem norm_mix (a b : F) (z : C) :
        D (cadd (creal a) (M (creal b) z)) =
            a*a+b*b*D z+(a*b+a*b)*z.1 := by
    rw [creal_scale]
    let A := PE.var o
    let B := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [a,b,z.1,z.2]) (show polyCheck
        ((A+B*X)*(A+B*X)+(PE.zero+B*Y)*(PE.zero+B*Y))
        (A*A+B*B*(X*X+Y*Y)+(A*B+A*B)*X) = true from by decide +kernel)

theorem one_overlap (b : TreeN) (z : C) :
        overlapRead b z (full (s o)) =
            cadd (creal (𝟙+ -R b)) (M (creal (R b)) (csq z)) := by
    rw [full_overlap,CNNA.MirrorOverlap.overlap_exact]
    unfold outletFiniteMoment sumPower
    change cadd (M (creal (𝟙+ -R b)) (cadd U czero))
        (M (creal (cl104Pow (R b) (s o))) (csq (outletPhase U z (s o)))) = _
    rw [cl104_pow_succ]
    have hphase : outletPhase U z (s o) = z := by
        unfold outletPhase
        rw [r240_power_succ,r173Rotation_mul_comm U,r173Rotation_mul_one]
        change M z U = z
        exact r173Rotation_mul_one z
    rw [hphase]
    change cadd (M (creal (𝟙+ -R b)) U) (M (creal (R b*𝟙)) (csq z)) = _
    rw [r173Rotation_mul_one,mul_one]

theorem one_norm (b : TreeN) (z : C) (hz : r173RotationUnit z) :
        D (overlapRead b z (full (s o))) =
            𝟙+ -(CNNA.ReadError.four*R b*(𝟙+ -R b)*(z.2*z.2)) := by
    have hu : D (csq z) = 𝟙 := r173Rotation_mul_unit _ _ hz hz
    change z.1*z.1+z.2*z.2 = 𝟙 at hz
    have hs : (csq z).1 = 𝟙+ -(z.2*z.2+z.2*z.2) := by
        change z.1*z.1+ -(z.2*z.2) = _
        rw [← hz,neg_add,← add_assoc,add_assoc (z.1*z.1),add_neg_cancel,add_zero]
    rw [one_overlap,norm_mix,hu,mul_one,hs]
    let X := PE.var o
    let Y := PE.var (s o)
    let T := PE.one+PE.one
    let Z := PE.one+ -X
    exact polyCheck_sound (lookup [R b,z.2*z.2]) (show polyCheck
        (Z*Z+X*X+(Z*X+Z*X)*(PE.one+ -(Y+Y)))
        (PE.one+ -((T+T)*X*Z*Y)) = true from by decide +kernel)

theorem one_norm_strict (b : TreeN) (z : C) (hz : r173RotationUnit z)
        (hr : 𝟘 < R b) (hr₁ : R b < 𝟙) (hi : 𝟘 < z.2*z.2) :
        D (overlapRead b z (full (s o))) < 𝟙 := by
    have h₀ : (𝟘 : F) < 𝟙 := TreeR.zero_lt_one
    have h₁ := TreeR.add_lt_add_right (𝟙 : F) h₀
    rw [zero_add] at h₁
    have h₂ : (𝟘 : F) < 𝟙+𝟙 := TreeR.lt_trans h₀ h₁
    have h₃ := TreeR.add_lt_add_right (𝟙+𝟙 : F) h₂
    rw [zero_add] at h₃
    have hf : 𝟘 < CNNA.ReadError.four := TreeR.lt_trans h₂ h₃
    have he : 𝟘 < 𝟙+ -R b := by
        have h := TreeR.add_lt_add_right (-R b) hr₁
        rw [add_neg_cancel] at h
        exact h
    have h := TreeR.mul_pos (TreeR.mul_pos (TreeR.mul_pos hf hr) he) hi
    have h' := TreeR.add_lt_add_right (-(CNNA.ReadError.four*R b*(𝟙+ -R b)*(z.2*z.2))) h
    rw [zero_add,add_neg_cancel] at h'
    have hh := TreeR.add_lt_add_right (𝟙 : F) h'
    rw [zero_add,add_comm] at hh
    rw [one_norm b z hz]
    exact hh

end CNNA.OneStepVisibility
