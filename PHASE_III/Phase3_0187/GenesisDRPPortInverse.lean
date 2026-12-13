import Phase3_0186.GenesisDRPProtectedBurst
import LocalStar.PolyIdentity

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless
open Energy

local notation "R" => TreeR QStar

def ffDRPBackMouth (g : FFLateralSite) (f : TreeN) (e s : R) : R :=
    e * ffRecordSelfAmplitude g f +
      s * (-(omegaRealTwo * ((𝟙 + -ffRecordAngle g f) * ffRecordAngle g f)))

def ffDRPBackMemory (g : FFLateralSite) (f : TreeN) (e s : R) : R :=
    e * omegaRealTwo + s * ffRecordSelfAmplitude g f

private def x0 : PE := PE.var TreeN.zero
private def x1 : PE := PE.var (TreeN.succ TreeN.zero)
private def x2 : PE := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
private def tw : PE := PE.one + PE.one
private def cP : PE := tw * x0 + -PE.one
private def dP : PE := tw * ((PE.one + -x0) * x0)
private def aP : PE := x1 * cP + x2 * -dP
private def tP : PE := x1 * tw + x2 * cP

private theorem drpPortLeftEmitCert :
    polyCheck (aP * cP + tP * dP) x1 = true := by decide +kernel

private theorem drpPortLeftNextCert :
    polyCheck (aP * -tw + tP * cP) x2 = true := by decide +kernel

private theorem drpPortRightMouthCert :
    polyCheck ((x1*cP+x2*dP)*cP+(x1* -tw+x2*cP)* -dP) x1 = true := by decide +kernel

private theorem drpPortRightMemoryCert :
    polyCheck ((x1*cP+x2*dP)*tw+(x1* -tw+x2*cP)*cP) x2 = true := by decide +kernel

theorem ff_drp_port_inverse_backward (g : FFLateralSite) (f : TreeN) (e s : R) :
    let a := ffDRPBackMouth g f e s
    let t := ffDRPBackMemory g f e s
    ffDRPEmit g f a t = e ∧ ffDRPNext g f a t = s := by
    refine ⟨?_,?_⟩
    · exact polyCheck_sound (ρ := lookup [ffRecordAngle g f,e,s]) drpPortLeftEmitCert
    · exact polyCheck_sound (ρ := lookup [ffRecordAngle g f,e,s]) drpPortLeftNextCert

theorem ff_drp_port_inverse_forward (g : FFLateralSite) (f : TreeN) (a t : R) :
    let e := ffDRPEmit g f a t
    let s := ffDRPNext g f a t
    ffDRPBackMouth g f e s = a ∧ ffDRPBackMemory g f e s = t := by
    refine ⟨?_,?_⟩
    · exact polyCheck_sound (ρ := lookup [ffRecordAngle g f,a,t]) drpPortRightMouthCert
    · exact polyCheck_sound (ρ := lookup [ffRecordAngle g f,a,t]) drpPortRightMemoryCert

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_port_inverse_backward
#print axioms LocalStar.Rootless.ff_drp_port_inverse_forward

