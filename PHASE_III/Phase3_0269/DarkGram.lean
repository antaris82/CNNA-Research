import Phase3_0269.QuietTerminal
import Phase3_0269.DarkCost

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.DarkCost CNNA.QuietTerminal
namespace CNNA.DarkGram

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => cl104A
local notation "T" => cl104Beta
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => nativeOutletSurvival

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def scale (k : F) (z : C) : C := (k*z.1,k*z.2)
def dot (z w : C) : F := z.1*w.1+z.2*w.2
def raw (p q : F) (z : C) : C := ((𝟙+p)*z.1+q*z.2,q*z.1+(𝟙+ -p)*z.2)
def gram (v z : C) : C := scale c109Half (raw v.2 v.1 z)
def dual (b : TreeN) (v z : C) : C := scale (factor b) (raw (-v.2) (-v.1) z)

theorem scale_scale (a b : F) (z : C) :
        scale a (scale b z) = scale (a*b) z := by
    unfold scale
    dsimp only
    rw [mul_assoc,mul_assoc]

theorem raw_scale (p q t : F) (z : C) : raw p q (scale t z) = scale t (raw p q z) := by
    unfold raw scale
    dsimp only
    rw [left_distrib t,left_distrib t,mul_left_comm (𝟙+p) t,mul_left_comm q t,
        mul_left_comm q t,mul_left_comm (𝟙+ -p) t]

theorem raw_inverse (p q : F) (z : C) :
        raw p q (raw (-p) (-q) z) = scale (𝟙+ -(p*p+q*q)) z := by
    let P := PE.var o
    let Q := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    let U := PE.one
    let H := (U+ -P)*X+(-Q)*Y
    let K := (-Q)*X+(U+ -(-P))*Y
    let L := U+ -(P*P+Q*Q)
    let e := lookup [p,q,z.1,z.2]
    refine Prod.ext ?_ ?_
    · exact polyCheck_sound e (show polyCheck ((U+P)*H+Q*K) (L*X) = true from by decide +kernel)
    · exact polyCheck_sound e (show polyCheck (Q*H+(U+ -P)*K) (L*Y) = true from by decide +kernel)

theorem determinant (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) :
        c109Half * factor b * (𝟙+ -(v.2*v.2+v.1*v.1)) = R b+R b := by
    have hh : D v * factor b = 𝟙+ -R b := (MomentGap.rotor_moment b v hv).symm
    rw [add_comm (v.2*v.2),mul_assoc,left_distrib (factor b),mul_one,mul_neg,
        mul_comm (factor b) _,← r173RotationNorm,hh]
    have he : factor b + -(𝟙+ -R b) = (R b+R b)+(R b+R b) := by
        let r := PE.var o
        let u := PE.one
        exact polyCheck_sound (lookup [R b]) (show polyCheck
            ((u+((r+r)+r))+ -(u+ -r)) ((r+r)+(r+r)) = true from by decide +kernel)
    rw [he,left_distrib,← right_distrib,c109_half_double,one_mul]

theorem gram_dual (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) (z : C) :
        gram v (dual b v z) = scale (R b+R b) z := by
    rw [gram,dual,raw_scale,raw_inverse,scale_scale,scale_scale,determinant b v hv]

theorem dual_gram (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) (z : C) :
        dual b v (gram v z) = scale (R b+R b) z := by
    have h := raw_inverse (-v.2) (-v.1) z
    rw [neg_neg,neg_neg,neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg] at h
    rw [dual,gram,raw_scale,h,scale_scale,scale_scale,mul_comm (factor b) c109Half,determinant b v hv]

theorem raw_form (p q : F) (z : C) :
        dot z (raw p q z) =
            D z + ((z.2*z.1+z.1*z.2)*q + (z.1*z.1+ -(z.2*z.2))*p) := by
    let P := PE.var o
    let Q := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    let U := PE.one
    exact polyCheck_sound (lookup [p,q,z.1,z.2]) (show polyCheck
        (X*((U+P)*X+Q*Y)+Y*(Q*X+(U+ -P)*Y))
        ((X*X+Y*Y)+((Y*X+X*Y)*Q+(X*X+ -(Y*Y))*P)) = true from by decide +kernel)

theorem dot_scale (k : F) (z w : C) : dot z (scale k w) = k*dot z w := by
    unfold dot scale
    dsimp only
    rw [left_distrib,mul_left_comm z.1 k,mul_left_comm z.2 k]

theorem gram_form (v z : C) : dot z (gram v z) = (D z+gap z v)*c109Half := by
    rw [gram,dot_scale,raw_form,mul_comm c109Half]
    rfl

theorem score_limit (p : OmegaNode o) (c : SixArm.Site) (b : TreeN) (z v : C)
        (hz : r173RotationUnit z) (hv : MomentSpec (R b) (rotor b) v) :
        ConvergesTo (SixArm.score p c b (rotor b) plus (SixArm.prepare p c z)) (dot z (gram v z)) := by
    rw [gram_form,hz]
    exact (quiet_scores_limit p c b z v hz hv).1

theorem coefficients (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) :
        factor b*v.1 = 𝟙+ -(R b*(A b*A b+ -(T b*T b))) ∧
        factor b*v.2 = R b*(T b*A b+A b*T b) := by
    have h := scaled_moment b v hv
    rw [momentDenominator,creal_scale,creal_scale] at h
    have hc := congrArg Prod.snd h
    change 𝟘+ -(R b*(T b*A b+A b*T b)) = factor b*(-v.2) at hc
    rw [zero_add,mul_neg] at hc
    have hd := congrArg (fun t => -t) hc
    change -(-(R b*(T b*A b+A b*T b))) = -(-(factor b*v.2)) at hd
    rw [neg_neg,neg_neg] at hd
    exact ⟨(congrArg Prod.fst h).symm,hd.symm⟩

theorem inverse_cost (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) (z : C) :
        dot z (dual b v z) = cost b z + (R b + R b)*D z := by
    obtain ⟨h₁,h₂⟩ := coefficients b v hv
    rw [dual,dot_scale,raw_form,left_distrib (factor b),left_distrib (factor b),
        mul_left_comm (factor b) (z.2*z.1+z.1*z.2),mul_left_comm (factor b) (z.1*z.1+ -(z.2*z.2)),
        mul_neg (factor b) v.1,mul_neg (factor b) v.2,h₁,h₂]
    have h : cost b z + (R b + R b)*D z =
            cost b z + (R b + R b)*D z +
            -((R b*D z)*((A b*A b+T b*T b)+ -𝟙)) := by
        rw [DarkCost.unit,add_neg_cancel,mul_zero,neg_zero,add_zero]
    rw [h]
    let a := PE.var o
    let t := PE.var (s o)
    let x := PE.var (s (s o))
    let y := PE.var (s (s (s o)))
    let u := PE.one
    let r := a*a
    let d := x*x+y*y
    let k := u+((r+r)+r)
    let p := x+y
    let q := x+ -y
    let w := a*(a*p+ -(t*q))
    let m := u+ -(r*(a*a+ -(t*t)))
    let j := r*(t*a+a*t)
    exact polyCheck_sound (lookup [A b,T b,z.1,z.2]) (show polyCheck
        (k*d+((y*x+x*y)*(-m)+(x*x+ -(y*y))*(-j)))
        ((w*w+q*q)+(r+r)*d+ -((r*d)*((a*a+t*t)+ -u))) = true from by decide +kernel)

theorem gram_inverse (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) :
        ∃ i : F, 𝟘 < i ∧ (R b+R b)*i = 𝟙 ∧
            ∀ z, gram v (scale i (dual b v z)) = z ∧ scale i (dual b v (gram v z)) = z ∧
                dot z (scale i (dual b v z)) = D z + i*cost b z := by
    have hp := (native_outlet_survival_interval b).1
    obtain ⟨i,hi,he⟩ := positive_inverse _ (c109_pos_add (TreeR.le_of_lt hp) hp)
    have h (z : C) : scale i (scale (R b + R b) z) = z := by
        rw [scale_scale,he,scale,one_mul,one_mul]
    refine ⟨i,hi,(mul_comm _ _).trans he,?_⟩
    intro z
    refine ⟨?_,?_,?_⟩
    · have ha : gram v (scale i (dual b v z)) = scale i (gram v (dual b v z)) := by
          rw [gram,raw_scale,scale_scale,mul_comm c109Half,← scale_scale]
          rfl
      rw [ha,gram_dual b v hv,h]
    · rw [dual_gram b v hv,h]
    · rw [dot_scale,inverse_cost b v hv,left_distrib,← mul_assoc,he,one_mul,add_comm]

end CNNA.DarkGram
