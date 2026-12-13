import Phase3_0125.MarkedChart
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

private theorem ff_sky_null_polynomial (a b c d : F) :
    ((((((a*a)+(b*b))+((c*c)+(d*d)))*(((a*a)+(b*b))+((c*c)+(d*d))))+-((((a*c)+(b*d))+((a*c)+(b*d)))*(((a*c)+(b*d))+((a*c)+(b*d)))))+((-((((b*c)+-(a*d))+((b*c)+-(a*d)))*(((b*c)+-(a*d))+((b*c)+-(a*d)))))+-((((a*a)+(b*b))+-((c*c)+(d*d)))*(((a*a)+(b*b))+-((c*c)+(d*d)))))) = 𝟘 := by
    let pa := PE.var TreeN.zero
    let pb := PE.var TreeN.one
    let pc := PE.var (TreeN.succ TreeN.one)
    let pd := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck ((((((pa*pa)+(pb*pb))+((pc*pc)+(pd*pd)))*(((pa*pa)+(pb*pb))+((pc*pc)+(pd*pd))))+-((((pa*pc)+(pb*pd))+((pa*pc)+(pb*pd)))*(((pa*pc)+(pb*pd))+((pa*pc)+(pb*pd)))))+((-((((pb*pc)+-(pa*pd))+((pb*pc)+-(pa*pd)))*(((pb*pc)+-(pa*pd))+((pb*pc)+-(pa*pd)))))+-((((pa*pa)+(pb*pb))+-((pc*pc)+(pd*pd)))*(((pa*pa)+(pb*pb))+-((pc*pc)+(pd*pd)))))) PE.zero = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,c,d]) hc

private theorem ff_sky_energy_plus_polynomial (a b c d : F) :
    ((((a*a)+(b*b))+((c*c)+(d*d)))+(((a*a)+(b*b))+-((c*c)+(d*d)))) = (((a*a)+(b*b))+((a*a)+(b*b))) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var TreeN.one
    let pc := PE.var (TreeN.succ TreeN.one)
    let pd := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck ((((pa*pa)+(pb*pb))+((pc*pc)+(pd*pd)))+(((pa*pa)+(pb*pb))+-((pc*pc)+(pd*pd)))) (((pa*pa)+(pb*pb))+((pa*pa)+(pb*pb))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,c,d]) hc

private theorem ff_sky_energy_minus_polynomial (a b c d : F) :
    ((((a*a)+(b*b))+((c*c)+(d*d)))+-(((a*a)+(b*b))+-((c*c)+(d*d)))) = (((c*c)+(d*d))+((c*c)+(d*d))) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var TreeN.one
    let pc := PE.var (TreeN.succ TreeN.one)
    let pd := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck ((((pa*pa)+(pb*pb))+((pc*pc)+(pd*pd)))+-(((pa*pa)+(pb*pb))+-((pc*pc)+(pd*pd)))) (((pc*pc)+(pd*pd))+((pc*pc)+(pd*pd))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,c,d]) hc

def ffSkyQuadratic (a b c d : F) : R175Coordinates :=
    ⟨(a*a+b*b)+(c*c+d*d), (a*c+b*d)+(a*c+b*d),
      (b*c+ -(a*d))+(b*c+ -(a*d)), (a*a+b*b)+ -(c*c+d*d)⟩

theorem ff_sky_signed_null (p : N) (k : TreeN) (i : Child (r248Arity k)) (ρ : R248Word k)
    (a b c d : F) :
    r176TwistedPair p (r165ProjectorReflection p (p3dProjector p k (i::ρ) TreeN.one))
      (r175Embed p (p3fFrame4 p k i ρ) (ffSkyQuadratic a b c d))
      (r175Embed p (p3fFrame4 p k i ρ) (ffSkyQuadratic a b c d)) = 𝟘 := by
    rw [p3ea_increment_signed_pair]
    exact ff_sky_null_polynomial a b c d

theorem ff_sky_input_energy (p : N) (frame : R175Frame p) (a b c d : F) :
    (ffSkyQuadratic a b c d).y1 = E p (r175Embed p frame ⟨a,b,c,d⟩) := by
    rw [← omegaHaarCompletion_pair_self]
    exact (p3ea_chart_pair p frame ⟨a,b,c,d⟩ ⟨a,b,c,d⟩).symm

theorem ff_sky_channel_recovery (a b c d : F) :
    (ffSkyQuadratic a b c d).y1 + (ffSkyQuadratic a b c d).y4 = (a*a+b*b)+(a*a+b*b) ∧
    (ffSkyQuadratic a b c d).y1 + -(ffSkyQuadratic a b c d).y4 = (c*c+d*d)+(c*c+d*d) :=
    ⟨ff_sky_energy_plus_polynomial a b c d,ff_sky_energy_minus_polynomial a b c d⟩

private theorem ff_sky_spatial_polynomial (a b c d : F) :
    (((((a*c)+(b*d))+((a*c)+(b*d)))*(((a*c)+(b*d))+((a*c)+(b*d))))+(((((b*c)+-(a*d))+((b*c)+-(a*d)))*(((b*c)+-(a*d))+((b*c)+-(a*d))))+((((a*a)+(b*b))+-((c*c)+(d*d)))*(((a*a)+(b*b))+-((c*c)+(d*d)))))) = ((((a*a)+(b*b))+((c*c)+(d*d)))*(((a*a)+(b*b))+((c*c)+(d*d)))) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var TreeN.one
    let pc := PE.var (TreeN.succ TreeN.one)
    let pd := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck (((((pa*pc)+(pb*pd))+((pa*pc)+(pb*pd)))*(((pa*pc)+(pb*pd))+((pa*pc)+(pb*pd))))+(((((pb*pc)+-(pa*pd))+((pb*pc)+-(pa*pd)))*(((pb*pc)+-(pa*pd))+((pb*pc)+-(pa*pd))))+((((pa*pa)+(pb*pb))+-((pc*pc)+(pd*pd)))*(((pa*pa)+(pb*pb))+-((pc*pc)+(pd*pd)))))) ((((pa*pa)+(pb*pb))+((pc*pc)+(pd*pd)))*(((pa*pa)+(pb*pb))+((pc*pc)+(pd*pd)))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,c,d]) hc

theorem ff_sky_spatial_square (a b c d : F) :
    let q := ffSkyQuadratic a b c d
    q.y2*q.y2+(q.y3*q.y3+q.y4*q.y4) = q.y1*q.y1 := by
    dsimp only
    exact ff_sky_spatial_polynomial a b c d

theorem ff_sky_unit_section (a b c d : F) (h : (ffSkyQuadratic a b c d).y1 = 𝟙) :
    let q := ffSkyQuadratic a b c d
    q.y2*q.y2+(q.y3*q.y3+q.y4*q.y4) = 𝟙 := by
    dsimp only
    rw [ff_sky_spatial_square,h,mul_one]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_sky_signed_null
#print axioms LocalStar.Rootless.ff_sky_input_energy
#print axioms LocalStar.Rootless.ff_sky_channel_recovery

#print axioms LocalStar.Rootless.ff_sky_spatial_square
#print axioms LocalStar.Rootless.ff_sky_unit_section
