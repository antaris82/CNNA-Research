import RegionalWidth

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.FreeFlight
namespace CNNA.DirectedLoad
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def invariant (a b : F) : F := sq (a+b)+ -sq (a+ -b)

theorem one_sided_strict (a b u : F) (hb : 𝟘 < b) (hu : 𝟘 < u) :
    invariant a b < invariant (u+a) b := by
    have h := load_invariant a b u 𝟘
    rw [zero_add,zero_mul,mul_zero,add_zero,add_zero] at h
    change invariant (u+a) b = invariant a b+FreeFlight.four*(u*b) at h
    rw [h]
    have hp := TreeR.add_le_add_left (𝟙 : F) (TreeR.le_of_lt TreeR.zero_lt_one)
    rw [add_zero] at hp
    have ht := TreeR.lt_of_lt_of_le TreeR.zero_lt_one hp
    have hpos := TreeR.mul_pos (TreeR.mul_pos ht ht) (TreeR.mul_pos hu hb)
    have hh := TreeR.add_lt_add_right (invariant a b) hpos
    rw [zero_add,add_comm _ (invariant a b)] at hh
    exact hh

theorem rest_load (a u : F) :
    invariant (u+a) a = sq (a+a)+(a+a+a+a)*u := by
    unfold invariant sq
    let A := PE.var o
    let U := PE.var (s o)
    exact polyCheck_sound (lookup [a,u]) (show polyCheck
        ((U+A+A)*(U+A+A)+ -((U+A+ -A)*(U+A+ -A)))
        ((A+A)*(A+A)+(A+A+A+A)*U) = true from by decide +kernel)

theorem rest_energy_remainder (e d r : F) (hr : r*r=e*e+(e+e)*d) :
    (e+d+ -r)*(e+d+r)=d*d := by
    have h : (e+d+ -r)*(e+d+r)=e*e+(e+e)*d+d*d+ -(r*r) := by
        let E := PE.var o
        let D := PE.var (s o)
        let R := PE.var (s (s o))
        exact polyCheck_sound (lookup [e,d,r]) (show polyCheck
            ((E+D+ -R)*(E+D+R)) (E*E+(E+E)*D+D*D+ -(R*R)) = true from by decide +kernel)
    rw [h,hr,add_comm (e*e+(e+e)*d),add_assoc,add_neg_cancel,add_zero]

end CNNA.DirectedLoad
