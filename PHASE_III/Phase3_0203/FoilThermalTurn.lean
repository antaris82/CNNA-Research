import Phase3_0202.FoilMultiChannelCycle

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

private theorem ff_turn_first_poly (c s x y : F) :
    ((-x)+-((((c*(-x))+(s*y))+((c*(-x))+(s*y)))*c)) = (((((c*c)+-(s*s))*x)+-(((c*s)+(c*s))*y))+((((c*c)+(s*s))+-𝟙)*x)) := by
    let pc := PE.var TreeN.zero
    let ps := PE.var TreeN.one
    let px := PE.var (TreeN.succ TreeN.one)
    let py := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck ((-px)+-((((pc*(-px))+(ps*py))+((pc*(-px))+(ps*py)))*pc)) (((((pc*pc)+-(ps*ps))*px)+-(((pc*ps)+(pc*ps))*py))+((((pc*pc)+(ps*ps))+-PE.one)*px)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [c,s,x,y]) hc

private theorem ff_turn_second_poly (c s x y : F) :
    (y+-((((c*(-x))+(s*y))+((c*(-x))+(s*y)))*s)) = (((((c*s)+(c*s))*x)+(((c*c)+-(s*s))*y))+-((((c*c)+(s*s))+-𝟙)*y)) := by
    let pc := PE.var TreeN.zero
    let ps := PE.var TreeN.one
    let px := PE.var (TreeN.succ TreeN.one)
    let py := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck (py+-((((pc*(-px))+(ps*py))+((pc*(-px))+(ps*py)))*ps)) (((((pc*ps)+(pc*ps))*px)+(((pc*pc)+-(ps*ps))*py))+-((((pc*pc)+(ps*ps))+-PE.one)*py)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [c,s,x,y]) hc

private theorem ff_turn_mean_poly (a b x y : F) :
    ((((a*x)+-(b*y))*((a*x)+-(b*y)))+(((a*x)+(b*y))*((a*x)+(b*y)))) = (((((a*a)*x)*x)+(((b*b)*y)*y))+((((a*a)*x)*x)+(((b*b)*y)*y))) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var TreeN.one
    let px := PE.var (TreeN.succ TreeN.one)
    let py := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck ((((pa*px)+-(pb*py))*((pa*px)+-(pb*py)))+(((pa*px)+(pb*py))*((pa*px)+(pb*py)))) (((((pa*pa)*px)*px)+(((pb*pb)*py)*py))+((((pa*pa)*px)*px)+(((pb*pb)*py)*py))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,x,y]) hc

private theorem ff_turn_drift_poly (a b x y : F) :
    (((((a*a)*x)*x)+(((b*b)*y)*y))+-(x*x)) = (((b*b)*((y*y)+-(x*x)))+((((a*a)+(b*b))+-𝟙)*(x*x))) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var TreeN.one
    let px := PE.var (TreeN.succ TreeN.one)
    let py := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck (((((pa*pa)*px)*px)+(((pb*pb)*py)*py))+-(px*px)) (((pb*pb)*((py*py)+-(px*px)))+((((pa*pa)+(pb*pb))+-PE.one)*(px*px))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,x,y]) hc

def ffTurnCos (c s : F) : F := c*c+ -(s*s)
def ffTurnSin (c s : F) : F := c*s+c*s

theorem ff_turn_chart_rotation (p : N) (u v w : H p) (h : FFMCGram p u v w)
    (c s x y z : F) (hn : c*c+s*s = 𝟙) :
    ffMCTurn p u v c s (ffMCChart p u v w x y z) =
      ffMCChart p u v w (ffTurnCos c s*x+ -(ffTurnSin c s*y))
        (ffTurnSin c s*x+ffTurnCos c s*y) z := by
    rw [ff_mc_turn_chart p u v w h,omegaRealTwo_mul_eq_add]
    have ha := ff_turn_first_poly c s x y
    have hb := ff_turn_second_poly c s x y
    rw [hn,add_neg_cancel,zero_mul,add_zero] at ha
    rw [hn,add_neg_cancel,zero_mul,neg_zero,add_zero] at hb
    unfold ffTurnCos ffTurnSin
    rw [ha,hb]

theorem ff_turn_symmetric_energy_sum (a b x y : F) :
    (a*x+ -(b*y))*(a*x+ -(b*y))+(a*x+b*y)*(a*x+b*y) =
      (a*a*x*x+b*b*y*y)+(a*a*x*x+b*b*y*y) :=
    ff_turn_mean_poly a b x y

theorem ff_turn_symmetric_mean_drift (a b x y : F) (hn : a*a+b*b = 𝟙) :
    (a*a*x*x+b*b*y*y)+ -(x*x) = b*b*(y*y+ -(x*x)) := by
    have h := ff_turn_drift_poly a b x y
    rw [hn,add_neg_cancel,zero_mul,add_zero] at h
    exact h

private theorem ff_turn_mirror_cos_poly (a b : F) :
    ((a*a)+-(b*b)) = (((-a)*(-a))+-(b*b)) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var TreeN.one
    have hc : polyCheck ((pa*pa)+-(pb*pb)) (((-pa)*(-pa))+-(pb*pb)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b]) hc

private theorem ff_turn_mirror_sin_poly (a b : F) :
    (-((b*a)+(a*b))) = (((-a)*b)+((-a)*b)) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var TreeN.one
    have hc : polyCheck (-((pb*pa)+(pa*pb))) (((-pa)*pb)+((-pa)*pb)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b]) hc

def ffTurnMirror (z : F × F) : F × F := (z.1,-z.2)

theorem ff_turn_native_double_coefficients (k : TreeN) :
    ffTurnMirror (r240Powers (ffFoilAdjacentCoord k) (TreeN.succ TreeN.one)) =
      (ffTurnCos (ffMCHalf k).1 (ffMCHalf k).2,ffTurnSin (ffMCHalf k).1 (ffMCHalf k).2) := by
    rw [r240_power_succ,r240_power_one]
    let a := (ffFoilAdjacentCoord k).1
    let b := (ffFoilAdjacentCoord k).2
    change (a*a+ -(b*b),-(b*a+a*b)) = ((-a)*(-a)+ -(b*b),(-a)*b+(-a)*b)
    exact Prod.ext (ff_turn_mirror_cos_poly a b) (ff_turn_mirror_sin_poly a b)


end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_turn_chart_rotation
#print axioms LocalStar.Rootless.ff_turn_symmetric_energy_sum
#print axioms LocalStar.Rootless.ff_turn_symmetric_mean_drift

#print axioms LocalStar.Rootless.ff_turn_native_double_coefficients
