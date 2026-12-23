import Phase3_0261.CL288JointStep

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.JointStep CNNA.PaperFNativeSampling
namespace CNNA.ModeClock
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "a" => cl104A

def gap (b : TreeN) : F := -cl104Beta b
def shift (b : TreeN) (q : C) : F := a b*q.2
def traceHalf (b : TreeN) (q : C) : F := a b*q.1
def current (x : C) : F := x.1*x.1+ -(x.2*x.2)
def compareRate (x : C) : F := x.1*x.2+x.1*x.2
def central (p m : F) (x : C) : C := (p*x.1+m*x.2,m*x.1+ -(p*x.2))
def scale (e : F) (x : C) : C := (e*x.1,e*x.2)
def eigen (p m e : F) (x : C) : Prop := central p m x = scale e x
def shell (p m e : F) : Prop := e*e = p*p+m*m

theorem unit_symbol (b : TreeN) (q : C) (hq : r173RotationUnit q) :
        traceHalf b q*traceHalf b q + (shift b q*shift b q+gap b*gap b) = 𝟙 := by
    change q.1*q.1+q.2*q.2 = 𝟙 at hq
    unfold gap traceHalf shift
    rw [← add_assoc,mul_mul_mul_comm (a b) q.1 (a b),mul_mul_mul_comm (a b) q.2 (a b),
        ← left_distrib,hq,mul_one,r67C_id7,add_comm,cl104_beta_sq]

theorem square_symbol (p m : F) (x : C) :
        central p m (central p m x) = scale (p*p+m*m) x := by
    let P := PE.var o
    let T := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    apply Prod.ext
    · exact polyCheck_sound (lookup [p,m,x.1,x.2]) (show polyCheck
          (P*(P*X+T*Y)+T*(T*X+ -(P*Y))) ((P*P+T*T)*X) = true from by decide +kernel)
    · exact polyCheck_sound (lookup [p,m,x.1,x.2]) (show polyCheck
          (T*(P*X+T*Y)+ -(P*(T*X+ -(P*Y)))) ((P*P+T*T)*Y) = true from by decide +kernel)

theorem mode_vector (p m e : F) (he : shell p m e) : eigen p m e (e+p,m) := by
    apply Prod.ext
    · change p*(e+p)+m*m = e*(e+p)
      rw [left_distrib,left_distrib,show e*e=p*p+m*m from he,mul_comm p e,add_assoc,add_comm (e*p)]
    · change m*(e+p)+ -(p*m) = e*m
      rw [left_distrib,mul_comm m p,add_assoc,add_neg_cancel,add_zero,mul_comm]

theorem read_current (x y : C) : x.1*y.1+ -(x.2*y.2) = y.1*x.1+ -(y.2*x.2) := by
    rw [mul_comm x.1,mul_comm x.2]

theorem current_response (p m e : F) (x : C) (he : eigen p m e x) :
        e*current x = p*D x := by
    have hx : e*x.1 = p*x.1+m*x.2 := (congrArg Prod.fst he).symm
    have hy : e*x.2 = m*x.1+ -(p*x.2) := (congrArg Prod.snd he).symm
    unfold current
    rw [left_distrib,mul_neg,← mul_assoc,← mul_assoc e x.2,hx,hy]
    let P := PE.var o
    let T := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [p,m,x.1,x.2]) (show polyCheck
        ((P*X+T*Y)*X+ -((T*X+ -(P*Y))*Y)) (P*(X*X+Y*Y)) = true from by decide +kernel)

theorem rate_response (p m e : F) (x : C) (he : eigen p m e x) :
        e*compareRate x = m*D x := by
    have hx : e*x.1 = p*x.1+m*x.2 := (congrArg Prod.fst he).symm
    have hy : e*x.2 = m*x.1+ -(p*x.2) := (congrArg Prod.snd he).symm
    have h : compareRate x = x.1*x.2+x.2*x.1 := by rw [compareRate,mul_comm x.2 x.1]
    rw [h,left_distrib,← mul_assoc,← mul_assoc e x.2,hx,hy]
    let P := PE.var o
    let T := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [p,m,x.1,x.2]) (show polyCheck
        ((P*X+T*Y)*Y+(T*X+ -(P*Y))*X) (T*(X*X+Y*Y)) = true from by decide +kernel)

theorem mode_shell (p m e : F) (x : C) (he : eigen p m e x) (hu : r173RotationUnit x) :
        shell p m e := by
    have hn := congrArg r173RotationNorm he
    have hh : D (central p m x) = (p*p+m*m)*D x := by
        let P := PE.var o
        let T := PE.var (s o)
        let X := PE.var (s (s o))
        let Y := PE.var (s (s (s o)))
        exact polyCheck_sound (lookup [p,m,x.1,x.2]) (show polyCheck
            ((P*X+T*Y)*(P*X+T*Y)+(T*X+ -(P*Y))*(T*X+ -(P*Y))) ((P*P+T*T)*(X*X+Y*Y))
               = true from by decide +kernel)
    have hl : D (scale e x) = (e*e)*D x := by
        change e*x.1*(e*x.1)+e*x.2*(e*x.2) = _
        rw [mul_mul_mul_comm e x.1 e,mul_mul_mul_comm e x.2 e,← left_distrib]
        rfl
    change D x = 𝟙 at hu
    rw [hh,hl,hu,mul_one,mul_one] at hn
    exact hn.symm

theorem rate_from_ports (x : C) : plus x+ -minus x = compareRate x := by
    have he : (x.1+x.2)*(x.1+x.2)+ -((x.1+ -x.2)*(x.1+ -x.2)) = compareRate x+compareRate x := by
        let X := PE.var o
        let Y := PE.var (s o)
        exact polyCheck_sound (lookup [x.1,x.2]) (show polyCheck
            ((X+Y)*(X+Y)+ -((X+ -Y)*(X+ -Y))) ((X*Y+X*Y)+(X*Y+X*Y)) = true from by decide +kernel)
    unfold plus minus
    rw [← neg_mul,← right_distrib,he,right_distrib,← left_distrib,c109_half_double,mul_one]

theorem quadratures (x : C) : current x*current x+compareRate x*compareRate x = D x*D x :=
    by
        have h := r173Rotation_norm_identity x.1 x.2 x.1 x.2
        rw [mul_comm x.2 x.1] at h
        exact h

theorem kinetic (p m e : F) (he : shell p m e) : (e+ -m)*(e+m)=p*p := by
    have ha : (e+ -m)*(e+m)=e*e+ -(m*m) := by
        let X := PE.var o
        let Y := PE.var (s o)
        exact polyCheck_sound (lookup [e,m]) (show polyCheck
            ((X+ -Y)*(X+Y)) (X*X+ -(Y*Y)) = true from by decide +kernel)
    rw [ha,show e*e=p*p+m*m from he,add_assoc,add_neg_cancel,add_zero]

end CNNA.ModeClock
