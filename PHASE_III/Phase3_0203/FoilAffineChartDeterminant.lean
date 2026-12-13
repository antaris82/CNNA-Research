import Phase3_0201.FoilO6LieContraction

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "S" => omegaHaarCompletion_scale

private theorem ff_chart_det_polynomial (t a d e : F) :
    (((t+a)*(t+-a))+-((d+-e)*(d+e))) = (((t*t)+(e*e))+-((a*a)+(d*d))) := by
    let pt := PE.var TreeN.zero
    let pa := PE.var TreeN.one
    let pd := PE.var (TreeN.succ TreeN.one)
    let pe := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck (((pt+pa)*(pt+-pa))+-((pd+-pe)*(pd+pe))) (((pt*pt)+(pe*pe))+-((pa*pa)+(pd*pd))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [t,a,d,e]) hc

private theorem ff_chart_affine_first (t a d e x y : F) :
    (((a*x)+((d+-e)*y))+-((-t)*x)) = (((t+a)*x)+((d+-e)*y)) := by
    let pt := PE.var TreeN.zero
    let pa := PE.var TreeN.one
    let pd := PE.var (TreeN.succ TreeN.one)
    let pe := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    let px := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
    let py := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))
    have hc : polyCheck (((pa*px)+((pd+-pe)*py))+-((-pt)*px)) (((pt+pa)*px)+((pd+-pe)*py)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [t,a,d,e,x,y]) hc

private theorem ff_chart_affine_second (t a d e x y : F) :
    ((((d+e)*x)+-(a*y))+-((-t)*y)) = (((d+e)*x)+((t+-a)*y)) := by
    let pt := PE.var TreeN.zero
    let pa := PE.var TreeN.one
    let pd := PE.var (TreeN.succ TreeN.one)
    let pe := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    let px := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
    let py := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))
    have hc : polyCheck ((((pd+pe)*px)+-(pa*py))+-((-pt)*py)) (((pd+pe)*px)+((pt+-pa)*py)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [t,a,d,e,x,y]) hc

def ffO6AffineChartAction (p : N) (k : TreeN) (i : Child (r248Arity k)) (t a d e : F) (x : H p) : H p :=
    omegaHaarCompletion_difference p (ffO6LinearTriple p k i a d e x) (S p (-t) x)

theorem ff_o6_affine_chart_action (p : N) (k : TreeN) (i : Child (r248Arity k)) (t a d e : F) :
    ffO6ActsInChart p k i (ffO6AffineChartAction p k i t a d e) (t+a) (d+ -e) (d+e) (t+ -a) := by
    intro x y
    unfold ffO6AffineChartAction
    rw [ff_o6_linear_triple_chart,ff_o6_chart_scale,ff_o6_chart_difference]
    rw [ff_chart_affine_first t a d e x y,ff_chart_affine_second t a d e x y]

theorem ff_o6_affine_chart_det (t a d e : F) :
    (t+a)*(t+ -a)+ -((d+ -e)*(d+e)) = (t*t+e*e)+ -(a*a+d*d) :=
    ff_chart_det_polynomial t a d e

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o6_affine_chart_action
#print axioms LocalStar.Rootless.ff_o6_affine_chart_det
