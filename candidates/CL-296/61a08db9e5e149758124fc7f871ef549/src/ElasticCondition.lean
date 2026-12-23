import OmegaLiftTreeN

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.Elastic CNNA.OmegaLiftTreeN CNNA.SixArm
namespace CNNA.ElasticCondition

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "S" => r179ComplexScale
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode TreeN.zero

def diff (z w : C) : C := (z.1+ -w.1,z.2+ -w.2)

theorem norm_nonneg (z : C) : 𝟘 ≤ D z := by
    have h := TreeR.add_le_add (c109_mul_self_nonneg z.1) (c109_mul_self_nonneg z.2)
    rw [zero_add] at h
    exact h

theorem scaled_difference (z w : C) (d e : F)
        (hz : r173RotationUnit z) (hw : r173RotationUnit w) :
        D (diff (S d z) (S e w)) = (d+ -e)*(d+ -e)+d*e*D (diff z w) := by
    have he : D (diff (S d z) (S e w)) =
            (d*d+ -(d*e))*D z+(e*e+ -(d*e))*D w+d*e*D (diff z w) := by
        let A := PE.var o
        let B := PE.var (s o)
        let X := PE.var (s (s o))
        let Y := PE.var (s (s (s o)))
        let U := PE.var (s (s (s (s o))))
        let V := PE.var (s (s (s (s (s o)))))
        let L := (A*X+ -(B*U))*(A*X+ -(B*U))+(A*Y+ -(B*V))*(A*Y+ -(B*V))
        let R := (A*A+ -(A*B))*(X*X+Y*Y)+(B*B+ -(A*B))*(U*U+V*V)+A*B*((X+ -U)*(X+ -U)+(Y+ -V)*(Y+ -V))
        exact polyCheck_sound (lookup [d,e,z.1,z.2,w.1,w.2])
            (show polyCheck L R = true from by decide +kernel)
    change D z = 𝟙 at hz
    change D w = 𝟙 at hw
    rw [he,hz,hw,mul_one,mul_one]
    have hh : (d*d+ -(d*e))+(e*e+ -(d*e)) = (d+ -e)*(d+ -e) := by
        let A := PE.var o
        let B := PE.var (s o)
        exact polyCheck_sound (lookup [d,e])
            (show polyCheck ((A*A+ -(A*B))+(B*B+ -(A*B))) ((A+ -B)*(A+ -B)) = true from by decide +kernel)
    rw [hh]

theorem conditioned (z w : C) (d e δ : F)
        (hz : r173RotationUnit z) (hw : r173RotationUnit w)
        (hδ : 𝟘 ≤ δ) (hd : δ ≤ d) (he : δ ≤ e) :
        δ*δ*D (diff z w) ≤ D (diff (S d z) (S e w)) := by
    have h₁ := TreeR.mul_le_mul_of_nonneg_left hδ he
    have h₂ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans hδ he) hd
    rw [mul_comm e δ,mul_comm e d] at h₂
    have h₃ := TreeR.mul_le_mul_of_nonneg_left (norm_nonneg (diff z w)) (TreeR.le_trans h₁ h₂)
    rw [mul_comm (D (diff z w)) _,mul_comm (D (diff z w)) _] at h₃
    have h₄ := TreeR.add_le_add_right (d*e*D (diff z w)) (c109_mul_self_nonneg (d+ -e))
    rw [zero_add] at h₄
    rw [scaled_difference z w d e hz hw]
    exact TreeR.le_trans h₃ h₄

variable (p : N) (c : Site) (a : TreeZ)

theorem coefficient_condition (v w : State p c a) (δ : F)
        (hδ : 𝟘 ≤ δ) (hv : δ ≤ density p c a v.x) (hw : δ ≤ density p c a w.x) :
        δ*δ*D (diff (coeff p c a v) (coeff p c a w)) ≤
          D (diff (M (CNNA.ContactTreeN.rtag p c a v.x) (CNNA.ContactTreeN.ltag p c a v.x))
                  (M (CNNA.ContactTreeN.rtag p c a w.x) (CNNA.ContactTreeN.ltag p c a w.x))) := by
    have h := conditioned _ _ _ _ δ (coeff_unit p c a v) (coeff_unit p c a w) hδ hv hw
    have h₁ := coeff_spec p c a v
    have h₂ := coeff_spec p c a w
    unfold normalizes at h₁ h₂
    change S (density p c a v.x) (coeff p c a v) = _ at h₁
    change S (density p c a w.x) (coeff p c a w) = _ at h₂
    rw [h₁,h₂] at h
    exact h


def sumC (z w : C) : C := (z.1+w.1,z.2+w.2)

theorem norm_sum_bound (z w : C) :
        D (sumC z w) ≤ (D z+D w)+(D z+D w) := by
    have h := TreeR.add_le_add (upper_sq z.1 w.1) (upper_sq z.2 w.2)
    change D (sumC z w) ≤ _ at h
    have h' : ((z.1*z.1+w.1*w.1)+(z.1*z.1+w.1*w.1))+
            ((z.2*z.2+w.2*w.2)+(z.2*z.2+w.2*w.2)) = (D z+D w)+(D z+D w) := by
        let A := PE.var o
        let B := PE.var (s o)
        let X := PE.var (s (s o))
        let Y := PE.var (s (s (s o)))
        exact polyCheck_sound (lookup [z.1,z.2,w.1,w.2]) (show polyCheck
          ((A*A+X*X)+(A*A+X*X)+((B*B+Y*Y)+(B*B+Y*Y)))
          (((A*A+B*B)+(X*X+Y*Y))+((A*A+B*B)+(X*X+Y*Y))) = true from by decide +kernel)
    rw [h'] at h
    exact h

theorem product_split (r l u v : C) :
        diff (M r l) (M u v) = sumC (M r (diff l v)) (M (diff r u) v) := by
    let A := PE.var o
    let B := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    let U := PE.var (s (s (s (s o))))
    let V := PE.var (s (s (s (s (s o)))))
    let P := PE.var (s (s (s (s (s (s o))))))
    let Q := PE.var (s (s (s (s (s (s (s o)))))))
    apply Prod.ext
    · exact polyCheck_sound (lookup [r.1,r.2,l.1,l.2,u.1,u.2,v.1,v.2])
        (show polyCheck ((A*X+ -(B*Y))+ -(U*P+ -(V*Q)))
          ((A*(X+ -P)+ -(B*(Y+ -Q)))+((A+ -U)*P+ -((B+ -V)*Q))) = true from by decide +kernel)
    · exact polyCheck_sound (lookup [r.1,r.2,l.1,l.2,u.1,u.2,v.1,v.2])
        (show polyCheck ((B*X+A*Y)+ -(V*P+U*Q))
          ((B*(X+ -P)+A*(Y+ -Q))+((B+ -V)*P+(A+ -U)*Q)) = true from by decide +kernel)

theorem product_bound (r l u v : C) :
        D (diff (M r l) (M u v)) ≤
          (D r*D (diff l v)+D (diff r u)*D v)+
          (D r*D (diff l v)+D (diff r u)*D v) := by
    rw [product_split]
    have h := norm_sum_bound (M r (diff l v)) (M (diff r u) v)
    rw [r173Rotation_norm_mul,r173Rotation_norm_mul] at h
    exact h

open CNNA.OmegaCellTreeN
open CNNA.ContactTreeN (rtag ltag next next2)
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair

theorem right_tag_bound (x y : H p) :
        D (diff (rtag p c a x) (rtag p c a y)) ≤ distSq p x y+distSq p x y := by
    have h₁ := sq_le p (omegaHaarCompletion_difference p x y) (right p c (next a)) (right_self p c (next a))
    have h₂ := sq_le p (omegaHaarCompletion_difference p x y) (right p c (next2 a)) (right_self p c (next2 a))
    rw [omegaHaarCompletion_pair_difference_left] at h₁ h₂
    exact TreeR.add_le_add h₁ h₂

theorem left_tag_bound (x y : H p) :
        D (diff (ltag p c a x) (ltag p c a y)) ≤ distSq p x y+distSq p x y := by
    have h₁ := sq_le p (omegaHaarCompletion_difference p x y) (left p c (next a)) (left_self p c (next a))
    have h₂ := sq_le p (omegaHaarCompletion_difference p x y) (left p c (next2 a)) (left_self p c (next2 a))
    rw [omegaHaarCompletion_pair_difference_left] at h₁ h₂
    unfold ltag cell probe
    rw [CSR.add_zero,CSR.add_zero]
    exact TreeR.add_le_add h₁ h₂

theorem state_condition (v w : State p c a) (δ E : F)
        (hδ : 𝟘 ≤ δ) (hv : δ ≤ density p c a v.x) (hw : δ ≤ density p c a w.x)
        (hr : D (rtag p c a v.x) ≤ E) (hl : D (ltag p c a w.x) ≤ E) :
        δ*δ*D (diff (coeff p c a v) (coeff p c a w)) ≤
            let T := E*(distSq p v.x w.x+distSq p v.x w.x)
            (T+T)+(T+T) := by
    have hd := omegaHaarCompletion_pair_nonneg p (omegaHaarCompletion_difference p v.x w.x)
    change 𝟘 ≤ distSq p v.x w.x at hd
    have hd' := TreeR.add_le_add hd hd
    rw [zero_add] at hd'
    have h₁ := TreeR.mul_le_mul_of_nonneg_left (norm_nonneg (rtag p c a v.x)) (left_tag_bound p c a v.x w.x)
    have h₂ := TreeR.mul_le_mul_of_nonneg_left hd' hr
    rw [mul_comm (distSq p v.x w.x+distSq p v.x w.x) _,mul_comm (distSq p v.x w.x+distSq p v.x w.x) _] at h₂
    have h₃ := TreeR.mul_le_mul_of_nonneg_left (norm_nonneg (ltag p c a w.x)) (right_tag_bound p c a v.x w.x)
    rw [mul_comm (D (ltag p c a w.x)) (D (diff (rtag p c a v.x) (rtag p c a w.x))),mul_comm (D (ltag p c a w.x)) (distSq p v.x w.x+distSq p v.x w.x)] at h₃
    have h₄ := TreeR.mul_le_mul_of_nonneg_left hd' hl
    rw [mul_comm (distSq p v.x w.x+distSq p v.x w.x) E] at h₄
    have h₅ := TreeR.add_le_add (TreeR.le_trans h₁ h₂) (TreeR.le_trans h₃ h₄)
    have h₆ := TreeR.add_le_add h₅ h₅
    exact TreeR.le_trans (coefficient_condition p c a v w δ hδ hv hw)
        (TreeR.le_trans (product_bound _ _ _ _) h₆)

end CNNA.ElasticCondition

