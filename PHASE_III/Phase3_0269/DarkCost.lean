import Phase3_0269.SixArmBudget

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget
namespace CNNA.DarkCost

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "A" => cl104A
local notation "T" => cl104Beta
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def sq (x : F) := x*x
def pos (z : C) := z.1+z.2
def negAxis (z : C) := z.1+ -z.2
def value (a t x y : F) := sq (a*(a*x+ -(t*y))) + sq y
def cost (b : TreeN) (z : C) := value (A b) (T b) (pos z) (negAxis z)
def bias (b : TreeN) (z w : C) := pos w + -(T b*(A b*pos z+ -(T b*negAxis z)))
def dark (b : TreeN) (z w : C) := T b*negAxis z + A b*negAxis w = 𝟘

theorem unit (b : TreeN) : A b*A b + T b*T b = 𝟙 := rotor_unit b

theorem bellman (a t x y p : F) (hu : a*a+t*t = 𝟙) :
        let z := a*x+ -(t*p)
        let e := p+ -(t*(a*x+ -(t*y)))
        (a*a*(p*p)+t*t*(y*y)) + (sq (a*z)+sq (y+ -(t*z))) =
            value a t x y + sq e := by
    intro z e
    have H : (a*a*(p*p)+t*t*(y*y)) + (sq (a*z)+sq (y+ -(t*z))) =
            value a t x y + sq e + ((a*a+t*t)+ -𝟙)*
                ((p*p*(t*t)+p*p)+ -((p*x*a*t)+(p*x*a*t))+
                ((x*y*a*t)+(x*y*a*t))+ -(y*y*(t*t))) := by
        let a' := PE.var o
        let t' := PE.var (s o)
        let x' := PE.var (s (s o))
        let y' := PE.var (s (s (s o)))
        let p' := PE.var (s (s (s (s o))))
        let z' := a'*x'+ -(t'*p')
        let v' := a'*(a'*x'+ -(t'*y'))
        let e' := p'+ -(t'*(a'*x'+ -(t'*y')))
        let j := PE.one
        let l := p'*x'*a'*t'
        let m := x'*y'*a'*t'
        exact polyCheck_sound (lookup [a,t,x,y,p]) (show polyCheck
            ((a'*a'*(p'*p')+t'*t'*(y'*y'))+((a'*z')*(a'*z')+(y'+ -(t'*z'))*(y'+ -(t'*z'))))
            ((v'*v'+y'*y')+e'*e'+((a'*a'+t'*t')+ -j)*
             ((p'*p'*(t'*t')+p'*p')+ -(l+l)+(m+m)+ -(y'*y'*(t'*t')))) = true from by decide +kernel)
    rw [hu,add_neg_cancel,zero_mul,add_zero] at H
    exact H

theorem turn_value (a t z q : F) (hu : a*a+t*t=𝟙) :
        value a t (a*z+t*q) (a*q+ -(t*z)) = sq (a*z)+sq (a*q+ -(t*z)) := by
    have h : a*(a*z+t*q)+ -(t*(a*q+ -(t*z))) = (a*a+t*t)*z := by
        let a' := PE.var o
        let t' := PE.var (s o)
        let z' := PE.var (s (s o))
        let q' := PE.var (s (s (s o)))
        exact polyCheck_sound (lookup [a,t,z,q]) (show polyCheck
            (a'*(a'*z'+t'*q')+ -(t'*(a'*q'+ -(t'*z')))) ((a'*a'+t'*t')*z') = true from by decide +kernel)
    rw [value,h,hu,one_mul]

theorem dark_back (a t y q : F) (hu : a*a+t*t=𝟙) (hd : t*y+a*q=𝟘) :
        a*(a*y+ -(t*q)) = y ∧ a*a*(q*q) = t*t*(y*y) := by
    have h : a*(a*y+ -(t*q)) = (a*a+t*t)*y+ -(t*(t*y+a*q)) := by
        let a' := PE.var o
        let t' := PE.var (s o)
        let y' := PE.var (s (s o))
        let q' := PE.var (s (s (s o)))
        exact polyCheck_sound (lookup [a,t,y,q]) (show polyCheck
            (a'*(a'*y'+ -(t'*q'))) ((a'*a'+t'*t')*y'+ -(t'*(t'*y'+a'*q'))) = true from by decide +kernel)
    rw [hu,one_mul,hd,mul_zero,neg_zero,add_zero] at h
    have hh := congrArg (fun z => -(t*y)+z) hd
    change -(t*y)+(t*y+a*q) = -(t*y)+𝟘 at hh
    rw [← add_assoc,neg_add_cancel,zero_add,add_zero] at hh
    refine ⟨h,?_⟩
    rw [mul_mul_mul_comm a a,mul_mul_mul_comm t t,hh,neg_mul,mul_neg,neg_neg]

theorem axis_energy (x : C) : pos x*pos x + negAxis x*negAxis x = D x+D x := by
    let i := PE.var o
    let j := PE.var (s o)
    exact polyCheck_sound (lookup [x.1,x.2]) (show polyCheck
        ((i+j)*(i+j)+(i+ -j)*(i+ -j)) ((i*i+j*j)+(i*i+j*j)) = true from by decide +kernel)

theorem axes (b : TreeN) (x w : C) :
        let v := collision b (rotor b) (x,w)
        let z := A b*pos x+ -(T b*pos w)
        let q := A b*negAxis x+ -(T b*negAxis w)
        pos v.1 = A b*z+T b*q ∧ negAxis v.1 = A b*q+ -(T b*z) ∧
        negAxis v.2 = T b*negAxis x+A b*negAxis w := by
    let a := PE.var o
    let t := PE.var (s o)
    let i := PE.var (s (s o))
    let j := PE.var (s (s (s o)))
    let k := PE.var (s (s (s (s o))))
    let l := PE.var (s (s (s (s (s o)))))
    let u := a*i+ -(t*k)
    let v := a*j+ -(t*l)
    let z := a*(i+j)+ -(t*(k+l))
    let q := a*(i+ -j)+ -(t*(k+ -l))
    let e := lookup [A b,T b,x.1,x.2,w.1,w.2]
    refine ⟨?_,?_,?_⟩
    · exact polyCheck_sound e (show polyCheck ((a*u+ -(t*v))+(t*u+a*v)) (a*z+t*q) = true from by decide +kernel)
    · exact polyCheck_sound e (show polyCheck ((a*u+ -(t*v))+ -(t*u+a*v)) (a*q+ -(t*z)) = true from by decide +kernel)
    · exact polyCheck_sound e (show polyCheck ((t*i+a*k)+ -(t*j+a*l)) (t*(i+ -j)+a*(k+ -l)) = true from by decide +kernel)

theorem one_step (b : TreeN) (x w : C)
        (hd : negAxis (collision b (rotor b) (x,w)).2 = 𝟘) :
        A b*A b*(D w+D w) + cost b (collision b (rotor b) (x,w)).1 =
        cost b x + sq (bias b x w) := by
    obtain ⟨hl,hr,ho⟩ := axes b x w
    obtain ⟨hb,hc⟩ := dark_back _ _ _ _ (unit b) (ho.symm.trans hd)
    rw [← axis_energy,left_distrib,hc,cost,hl,hr,turn_value _ _ _ _ (unit b),hb]
    exact bellman _ _ _ _ _ (unit b)

theorem optimal_step (b : TreeN) (x w : C)
        (hd : negAxis (collision b (rotor b) (x,w)).2 = 𝟘)
        (hp : pos w = T b*(A b*pos x+ -(T b*negAxis x))) :
        A b*A b*(D w+D w) = T b*T b*cost b x ∧
        cost b (collision b (rotor b) (x,w)).1 = A b*A b*cost b x := by
    have hu := unit b
    have hc := (dark_back _ _ _ _ hu ((axes b x w).2.2.symm.trans hd)).2
    have h : A b*A b*(D w+D w) = T b*T b*cost b x := by
        rw [← axis_energy,left_distrib,hc,hp,cost,value,left_distrib (T b*T b)]
        unfold sq
        rw [← mul_assoc (A b*A b) (T b*_),mul_assoc (A b*A b)]
        rw [mul_mul_mul_comm (T b) _ (T b),← mul_assoc (A b*A b),mul_comm (A b*A b) (T b*T b),mul_assoc]
        rw [mul_mul_mul_comm (A b) _ (A b)]
    refine ⟨h,?_⟩
    have hh := one_step b x w hd
    rw [h,bias,hp,add_neg_cancel,sq,zero_mul,add_zero] at hh
    have hr := congrArg (fun z => z*cost b x) hu
    change (A b*A b+T b*T b)*cost b x = 𝟙*cost b x at hr
    rw [right_distrib,one_mul,add_comm] at hr
    have hz := congrArg (fun z => -(T b*T b*cost b x)+z) (hh.trans hr.symm)
    rw [← add_assoc,neg_add_cancel,zero_add,← add_assoc,neg_add_cancel,zero_add] at hz
    exact hz

end CNNA.DarkCost
