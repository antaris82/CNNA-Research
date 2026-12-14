import Phase3_0200.FoilNativeFlow
import Phase3_0203.FoilThermalTurn

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "F" => TreeR QStar

set_option maxHeartbeats 10000000

theorem ff_ew_joint_rational_step_norm_poly (c d x y : QStar) :
    (c*x+ -(d*y))*(c*x+ -(d*y))+d*((x+c*y)*(x+c*y)) = (c*c+d)*(x*x+d*(y*y)) := by
    let pc := PE.var TreeN.zero
    let pd := PE.var (TreeN.succ (TreeN.zero))
    let px := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    let py := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
    have hc : polyCheck ((pc*px+ -(pd*py))*(pc*px+ -(pd*py))+pd*((px+pc*py)*(px+pc*py))) ((pc*pc+pd)*(px*px+pd*(py*py))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [c,d,x,y]) hc

theorem ff_ew_joint_energy_sum_poly (u v t : F) :
    (u+t*v)*(u+t*v)+(v+ -(t*u))*(v+ -(t*u)) = (u*u+v*v)*(𝟙+t*t) := by
    let pu := PE.var TreeN.zero
    let pv := PE.var (TreeN.succ (TreeN.zero))
    let pt := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    have hc : polyCheck ((pu+pt*pv)*(pu+pt*pv)+(pv+ -(pt*pu))*(pv+ -(pt*pu))) ((pu*pu+pv*pv)*(PE.one+pt*pt)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [u,v,t]) hc

theorem ff_ew_joint_left_error_poly (u v t : F) :
    (u+t*v)*(u+t*v)+ -(t*t*(u*u+v*v)) = u*(u*(𝟙+ -(t*t))+(t+t)*v) := by
    let pu := PE.var TreeN.zero
    let pv := PE.var (TreeN.succ (TreeN.zero))
    let pt := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    have hc : polyCheck ((pu+pt*pv)*(pu+pt*pv)+ -(pt*pt*(pu*pu+pv*pv))) (pu*(pu*(PE.one+ -(pt*pt))+(pt+pt)*pv)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [u,v,t]) hc

theorem ff_ew_joint_error_factor_norm_poly (u v t : F) :
    (u*(𝟙+ -(t*t))+(t+t)*v)*(u*(𝟙+ -(t*t))+(t+t)*v)+(v*(𝟙+ -(t*t))+ -((t+t)*u))*(v*(𝟙+ -(t*t))+ -((t+t)*u)) = (u*u+v*v)*((𝟙+t*t)*(𝟙+t*t)) := by
    let pu := PE.var TreeN.zero
    let pv := PE.var (TreeN.succ (TreeN.zero))
    let pt := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    have hc : polyCheck ((pu*(PE.one+ -(pt*pt))+(pt+pt)*pv)*(pu*(PE.one+ -(pt*pt))+(pt+pt)*pv)+(pv*(PE.one+ -(pt*pt))+ -((pt+pt)*pu))*(pv*(PE.one+ -(pt*pt))+ -((pt+pt)*pu))) ((pu*pu+pv*pv)*((PE.one+pt*pt)*(PE.one+pt*pt))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [u,v,t]) hc

def ffEWJointRationalCos (k : TreeN) : QStar :=
    let l := ffGapAdjacent k
    𝟙 + -((((𝟙+𝟙)*(𝟙+𝟙))*(𝟙+𝟙))*l*(𝟙+ -l))

def ffEWJointRationalDisc (k : TreeN) : QStar :=
    𝟙 + -(ffEWJointRationalCos k*ffEWJointRationalCos k)

def ffEWJointRationalStep (c d : QStar) (z : QStar × QStar) : QStar × QStar :=
    (c*z.1 + -(d*z.2), z.1+c*z.2)

theorem ff_ew_joint_rational_step_norm (c d : QStar) (z : QStar × QStar)
    (h : c*c+d = 𝟙) :
    let w := ffEWJointRationalStep c d z
    w.1*w.1+d*(w.2*w.2) = z.1*z.1+d*(z.2*z.2) := by
    change (c*z.1+ -(d*z.2))*(c*z.1+ -(d*z.2))+d*((z.1+c*z.2)*(z.1+c*z.2)) = _
    rw [ff_ew_joint_rational_step_norm_poly,h,one_mul]

def ffEWJointBeforeCross (c d : QStar) : TreeN → (QStar × QStar) →
    Option (TreeN × (QStar × QStar))
    | [], _ => none
    | _ :: fuel, z =>
        let w := ffEWJointRationalStep c d z
        if w.1*w.1 < d*(w.2*w.2) then some (TreeN.zero,z)
        else (ffEWJointBeforeCross c d fuel w).map (fun r => (TreeN.succ r.1,r.2))

def ffEWJointClock (k : TreeN) : Option (TreeN × (QStar × QStar)) :=
    ffEWJointBeforeCross (ffEWJointRationalCos k) (ffEWJointRationalDisc k)
        (r248Arity k) (𝟙,𝟘)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ew_joint_rational_step_norm_poly
#print axioms LocalStar.Rootless.ff_ew_joint_energy_sum_poly
#print axioms LocalStar.Rootless.ff_ew_joint_left_error_poly
#print axioms LocalStar.Rootless.ff_ew_joint_error_factor_norm_poly
#print axioms LocalStar.Rootless.ff_ew_joint_rational_step_norm
#print axioms LocalStar.Rootless.ffEWJointClock
