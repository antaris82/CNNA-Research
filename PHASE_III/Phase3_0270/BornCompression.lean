import Phase3_0270.JointReduction

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.BornCompression

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "W" => omegaHaarCompletion_energy
local notation "Δ" => omegaHaarCompletion_difference
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "R" => nativeOutletSurvival
local notation "H" => c109Half
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def sign (d : Bool) (z : C) : C := if d then cneg z else z

def dot (x y : C) : F := x.1*y.1+x.2*y.2

def form (a : F) (z x : C) : F :=
    (a*D x+(M (csq x) z).2)*H

def matrix (a : F) (z x : C) : C :=
    (((a+z.2)*x.1+z.1*x.2)*H,(z.1*x.1+(a+ -z.2)*x.2)*H)

theorem weight_eq (d : Bool) (v : C) : weight d v = (D v+(sign d (csq v)).2)*H := by
    let x := PE.var o
    let y := PE.var (s o)
    cases d
    · apply congrArg (fun z : F => z*H)
      exact polyCheck_sound (lookup [v.1,v.2]) (show polyCheck ((x+y)*(x+y))
        (x*x+y*y+(y*x+x*y)) = true from by decide +kernel)
    · apply congrArg (fun z : F => z*H)
      exact polyCheck_sound (lookup [v.1,v.2]) (show polyCheck ((x+ -y)*(x+ -y))
        (x*x+y*y+ -(y*x+x*y)) = true from by decide +kernel)

theorem emission_weight (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (w : State) (hw : quiet w) (d : Bool) (k : TreeN) :
        weight d (pulse b u w k) =
        H*(D w.x * outletMass (R b) k +
            (sign d (M (creal (outletMass (R b) k)) (csq (outletPhase w.x u k)))).2) := by
    have eq : weight d (pulse b u w k) = outletMass (R b) k * weight d (outletPhase w.x u k) := by
        rw [emission b u w hw]
        cases d
        · change plus (M (creal _) _) = _ * plus _
          rw [scale_plus,pulse_scale]
        · change minus (M (creal _) _) = _ * minus _
          rw [scale_minus,pulse_scale]
    have hn : D (outletPhase w.x u k) = D w.x := by
        have h : D (r240Powers u k) = 𝟙 := power_unit u hu k
        rw [outletPhase,r173Rotation_norm_mul,h,mul_one]
    rw [eq,weight_eq,hn,← mul_assoc,left_distrib,mul_comm (outletMass _ _) (D _),
        mul_comm _ H,creal_scale]
    cases d
    · rfl
    · change H*(_ + _ * -_) = H*(_ + -(_*_))
      rw [mul_neg]

theorem signed_sum (L : List TreeN) (d : Bool) (z : Stream) :
        sumRL L (fun k => (sign d (z k)).2) = (sign d (csum L z)).2 := by
    cases d
    · rfl
    · exact sumRL_neg (fun k => (z k).2) L

theorem quiet_form (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (w : State) (hw : quiet w) (d : Bool) (n : TreeN) :
        book (weight d) b u w n =
        form (gain b n) (sign d (outletFiniteMoment (R b) u n)) w.x := by
    unfold book
    rw [sumRL_congr _ (fun k _ => emission_weight b u hu w hw d k),sumRL_mul_left,
        sumRL_add,sumRL_mul_left,outlet_mass_prefix,signed_sum,outlet_phase_moment,
        mul_comm H,mul_comm (D w.x)]
    cases d
    · rfl
    · change (_ + -(M (csq w.x) _).2)*H = (_ + (M (csq w.x) (cneg _)).2)*H
      rw [cmul_neg]
      rfl

theorem reflect (a : F) (z x y : C) :
        dot x (matrix a z y) = dot y (matrix a z x) := by
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    let l := PE.var (s (s (s o)))
    let m := PE.var (s (s (s (s o))))
    let r := PE.var (s (s (s (s (s o)))))
    let t := PE.var (s (s (s (s (s (s o))))))
    let f := PE.var (s (s (s (s (s (s (s o)))))))
    exact polyCheck_sound (lookup [a,z.1,z.2,x.1,x.2,y.1,y.2,H]) (show polyCheck
        (l*(((i+k)*r+j*t)*f)+m*((j*r+(i+ -k)*t)*f))
        (r*(((i+k)*l+j*m)*f)+t*((j*l+(i+ -k)*m)*f)) = true from by decide +kernel)

theorem compute (a : F) (z x : C) : dot x (matrix a z x) = form a z x := by
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    let l := PE.var (s (s (s o)))
    let m := PE.var (s (s (s (s o))))
    let r := PE.var (s (s (s (s (s o)))))
    exact polyCheck_sound (lookup [a,z.1,z.2,x.1,x.2,H]) (show polyCheck
        (l*(((i+k)*l+j*m)*r)+m*((j*l+(i+ -k)*m)*r))
        ((i*(l*l+m*m)+((m*l+l*m)*j+(l*l+ -(m*m))*k))*r) = true from by decide +kernel)


private theorem distribute (x y v : C) :
        dot (c106Add x y) v = dot x v + dot y v := by
    change (x.1+y.1)*v.1+(x.2+y.2)*v.2 = _
    rw [right_distrib,right_distrib,add_add_add_comm]
    rfl

private theorem expand (f : C → C) (hs : ∀ x y, dot x (f y) = dot y (f x)) (x y : C) :
        dot (c106Add x y) (f (c106Add x y)) =
            (dot x (f x)+dot y (f y)) + (dot x (f y)+dot x (f y)) := by
    rw [distribute,hs x,hs y,distribute,distribute,hs y x,add_comm (dot x (f y)) (dot y (f y)),
        add_add_add_comm]

theorem identify (f : C → C) (a : F) (z : C)
        (hs : ∀ x y, dot x (f y) = dot y (f x))
        (hq : ∀ x, dot x (f x) = form a z x) (v : C) :
        f v = matrix a z v := by
    have eq (x : C) : dot x (f v) = dot x (matrix a z v) := by
        have h1 := expand f hs x v
        have h2 := expand (matrix a z) (reflect a z) x v
        rw [hq,hq,hq] at h1
        rw [compute,compute,compute] at h2
        have h := congrArg (fun r : F => r*H) (CRing.add_left_cancel (h1.symm.trans h2))
        change (_+_)*H = (_+_)*H at h
        rw [right_distrib,right_distrib,← left_distrib,← left_distrib,c109_half_double,mul_one,mul_one] at h
        exact h
    have he := eq (𝟙,𝟘)
    have hf := eq (𝟘,𝟙)
    simp only [dot,one_mul,zero_mul,add_zero,zero_add] at he hf
    exact Prod.ext he hf

theorem matrix_energy (a : F) (z x : C) :
        D (matrix a z x) = a * form a z x + (D z + -(a*a))*(H*H)*D x := by
    have ht : a * form a z x = ((H+H)*a)*form a z x := by rw [c109_half_double,one_mul]
    rw [ht]
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    let l := PE.var (s (s (s o)))
    let m := PE.var (s (s (s (s o))))
    let r := PE.var (s (s (s (s (s o)))))
    let x1 := ((i+k)*l+j*m)*r
    let x2 := (j*l+(i+ -k)*m)*r
    exact polyCheck_sound (lookup [a,z.1,z.2,x.1,x.2,H]) (show polyCheck
        (x1*x1+x2*x2)
        (((r+r)*i)*((i*(l*l+m*m)+((m*l+l*m)*j+(l*l+ -(m*m))*k))*r)
            + ((j*j+k*k)+ -(i*i))*(r*r)*(l*l+m*m)) = true from by decide +kernel)

theorem signed_norm (d : Bool) (z : C) : D (sign d z) = D z := by
    cases d
    · rfl
    · change (-z.1)*(-z.1)+(-z.2)*(-z.2) = _
      rw [neg_mul_neg,neg_mul_neg]
      rfl

end CNNA.BornCompression
