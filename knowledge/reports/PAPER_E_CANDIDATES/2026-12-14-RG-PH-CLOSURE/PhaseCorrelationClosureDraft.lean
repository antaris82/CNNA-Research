import Phase3_0203.FoilThermalTurn
import Phase3_0200.FoilDecisionTransfer

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "F" => TreeR QStar

set_option maxHeartbeats 10000000

theorem ff_ew_two_snapshot_complex_det_poly (x y u v a b c d : F) :
    ((x*x+y*y)+(a*a+b*b))*((u*u+v*v)+(c*c+d*d))+ -(((x*u+y*v)+(a*c+b*d))*((x*u+y*v)+(a*c+b*d))+((y*u+ -(x*v))+(b*c+ -(a*d)))*((y*u+ -(x*v))+(b*c+ -(a*d)))) = ((x*c+ -(y*d))+ -((a*u)+ -(b*v)))*((x*c+ -(y*d))+ -((a*u)+ -(b*v)))+((x*d+y*c)+ -(a*v+b*u))*((x*d+y*c)+ -(a*v+b*u)) := by
    let px := PE.var TreeN.zero
    let py := PE.var (TreeN.succ (TreeN.zero))
    let pu := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    let pv := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
    let pa := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero)))))
    let pb := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))))
    let pc := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero)))))))
    let pd := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))))))
    have h : polyCheck (((px*px+py*py)+(pa*pa+pb*pb))*((pu*pu+pv*pv)+(pc*pc+pd*pd))+ -(((px*pu+py*pv)+(pa*pc+pb*pd))*((px*pu+py*pv)+(pa*pc+pb*pd))+((py*pu+ -(px*pv))+(pb*pc+ -(pa*pd)))*((py*pu+ -(px*pv))+(pb*pc+ -(pa*pd))))) (((px*pc+ -(py*pd))+ -((pa*pu)+ -(pb*pv)))*((px*pc+ -(py*pd))+ -((pa*pu)+ -(pb*pv)))+((px*pd+py*pc)+ -(pa*pv+pb*pu))*((px*pd+py*pc)+ -(pa*pv+pb*pu))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [x,y,u,v,a,b,c,d]) h

theorem ff_ew_feeder_total_energy_poly (x y h : F) :
    (h*(x+y))*(h*(x+y))+(h*(x+ -y))*(h*(x+ -y)) = (h*h+h*h)*(x*x+y*y) := by
    let px := PE.var TreeN.zero
    let py := PE.var (TreeN.succ (TreeN.zero))
    let ph := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    have hc : polyCheck ((ph*(px+py))*(ph*(px+py))+(ph*(px+ -py))*(ph*(px+ -py))) ((ph*ph+ph*ph)*(px*px+py*py)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [x,y,h]) hc

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ew_two_snapshot_complex_det_poly
#print axioms LocalStar.Rootless.ff_ew_feeder_total_energy_poly
