import Phase3_0203.FoilThermalTurn
import Phase3_0201.FoilR249RotationPowers

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "F" => TreeR QStar

theorem ff_ew_phase_cross_norm (x y u v : F) :
    (x*u+y*v)*(x*u+y*v)+(y*u+ -(x*v))*(y*u+ -(x*v)) = (x*x+y*y)*(u*u+v*v) := by
    let px := PE.var TreeN.zero
    let py := PE.var (TreeN.succ (TreeN.zero))
    let pu := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    let pv := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
    have h : polyCheck ((px*pu+py*pv)*(px*pu+py*pv)+(py*pu+ -(px*pv))*(py*pu+ -(px*pv))) ((px*px+py*py)*(pu*pu+pv*pv)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [x,y,u,v]) h

theorem ff_ew_phase_common_real (a b x y u v : F) :
    (a*x+ -(b*y))*(a*u+ -(b*v))+(b*x+a*y)*(b*u+a*v) = (a*a+b*b)*(x*u+y*v) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var (TreeN.succ (TreeN.zero))
    let px := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    let py := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
    let pu := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero)))))
    let pv := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))))
    have h : polyCheck ((pa*px+ -(pb*py))*(pa*pu+ -(pb*pv))+(pb*px+pa*py)*(pb*pu+pa*pv)) ((pa*pa+pb*pb)*(px*pu+py*pv)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,x,y,u,v]) h

theorem ff_ew_phase_common_imag (a b x y u v : F) :
    (b*x+a*y)*(a*u+ -(b*v))+ -((a*x+ -(b*y))*(b*u+a*v)) = (a*a+b*b)*(y*u+ -(x*v)) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var (TreeN.succ (TreeN.zero))
    let px := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    let py := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
    let pu := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero)))))
    let pv := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))))
    have h : polyCheck ((pb*px+pa*py)*(pa*pu+ -(pb*pv))+ -((pa*px+ -(pb*py))*(pb*pu+pa*pv))) ((pa*pa+pb*pb)*(py*pu+ -(px*pv))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,x,y,u,v]) h

theorem ff_ew_phase_cross_parallelogram (x y u v : F) :
    (x+u)*(x+u)+(y+v)*(y+v)+((x+ -u)*(x+ -u)+(y+ -v)*(y+ -v)) = (x*x+y*y)+(x*x+y*y)+((u*u+v*v)+(u*u+v*v)) := by
    let px := PE.var TreeN.zero
    let py := PE.var (TreeN.succ (TreeN.zero))
    let pu := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    let pv := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
    have h : polyCheck ((px+pu)*(px+pu)+(py+pv)*(py+pv)+((px+ -pu)*(px+ -pu)+(py+ -pv)*(py+ -pv))) ((px*px+py*py)+(px*px+py*py)+((pu*pu+pv*pv)+(pu*pu+pv*pv))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [x,y,u,v]) h

theorem ff_ew_phase_mirror_read_difference (a b x y : F) :
    (a*x+b*y)*(a*x+b*y)+ -((a*x+ -(b*y))*(a*x+ -(b*y))) = ((a*b*x*y)+(a*b*x*y))+((a*b*x*y)+(a*b*x*y)) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var (TreeN.succ (TreeN.zero))
    let px := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    let py := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
    have h : polyCheck ((pa*px+pb*py)*(pa*px+pb*py)+ -((pa*px+ -(pb*py))*(pa*px+ -(pb*py)))) (((pa*pb*px*py)+(pa*pb*px*py))+((pa*pb*px*py)+(pa*pb*px*py))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,x,y]) h

theorem ff_ew_phase_common_unit_real (a b x y u v : F) (h : a*a+b*b = 𝟙) :
    (a*x+ -(b*y))*(a*u+ -(b*v))+(b*x+a*y)*(b*u+a*v) = x*u+y*v := by
    rw [ff_ew_phase_common_real,h,one_mul]

theorem ff_ew_phase_common_unit_imag (a b x y u v : F) (h : a*a+b*b = 𝟙) :
    (b*x+a*y)*(a*u+ -(b*v))+ -((a*x+ -(b*y))*(b*u+a*v)) = y*u+ -(x*v) := by
    rw [ff_ew_phase_common_imag,h,one_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ew_phase_cross_norm
#print axioms LocalStar.Rootless.ff_ew_phase_common_real
#print axioms LocalStar.Rootless.ff_ew_phase_common_imag
#print axioms LocalStar.Rootless.ff_ew_phase_cross_parallelogram
#print axioms LocalStar.Rootless.ff_ew_phase_mirror_read_difference
#print axioms LocalStar.Rootless.ff_ew_phase_common_unit_real
#print axioms LocalStar.Rootless.ff_ew_phase_common_unit_imag
