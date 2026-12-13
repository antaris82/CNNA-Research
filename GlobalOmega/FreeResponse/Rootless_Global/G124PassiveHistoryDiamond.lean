import Rootless_Global.G117IndependentDualNaturality

open ListOps

namespace LocalStar
namespace Rootless

theorem omegaPassiveHistory_diamond
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (c d : OmegaNode TreeN.zero)
    (g U Uc Ud Ucd Udc : OmegaNode TreeN.zero → QStar)
    (E Ec Ed Ecd Edc : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hc : OmegaFiniteFreeResponse (c :: vs) U Uc Ec)
    (hd : OmegaFiniteFreeResponse (d :: vs) U Ud Ed)
    (hcd : OmegaFiniteFreeResponse (d :: c :: vs) Uc Ucd Ecd)
    (hdc : OmegaFiniteFreeResponse (c :: d :: vs) Ud Udc Edc) :
    Ucd = Udc ∧ Ecd = Edc := by
  have hFirst := omegaIndependent_threeStage anchor vs (c :: vs)
    (d :: c :: vs) ha (fun v hv => Or.inr hv)
    (fun v hv => Or.inr hv)
    g U Uc Ucd E Ec Ecd hU hc hcd
  have hSecond := omegaIndependent_threeStage anchor vs (d :: vs)
    (c :: d :: vs) ha (fun v hv => Or.inr hv)
    (fun v hv => Or.inr hv)
    g U Ud Udc E Ed Edc hU hd hdc
  exact ⟨hFirst.2.1.trans hSecond.2.1.symm,
    hFirst.2.2.2.trans hSecond.2.2.2.symm⟩

theorem omegaPassiveHistory_dual_diamond
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (c d : OmegaNode TreeN.zero)
    (g h U Uc Ud Ucd Udc : OmegaNode TreeN.zero → QStar)
    (E Ec Ed Ecd Edc B : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hc : OmegaFiniteFreeResponse (c :: vs) U Uc Ec)
    (hd : OmegaFiniteFreeResponse (d :: vs) U Ud Ed)
    (hcd : OmegaFiniteFreeResponse (d :: c :: vs) Uc Ucd Ecd)
    (hdc : OmegaFiniteFreeResponse (c :: d :: vs) Ud Udc Edc)
    (hFlux : OmegaIndependentBoundaryFlux anchor vs g h B) :
    OmegaIndependentBoundaryFlux anchor (d :: c :: vs) Ucd h B ∧
      OmegaIndependentBoundaryFlux anchor (c :: d :: vs) Udc h B := by
  have hFirst := omegaIndependent_threeStage anchor vs (c :: vs)
    (d :: c :: vs) ha (fun v hv => Or.inr hv)
    (fun v hv => Or.inr hv)
    g U Uc Ucd E Ec Ecd hU hc hcd
  have hSecond := omegaIndependent_threeStage anchor vs (d :: vs)
    (c :: d :: vs) ha (fun v hv => Or.inr hv)
    (fun v hv => Or.inr hv)
    g U Ud Udc E Ed Edc hU hd hdc
  have hFluxFirst : OmegaIndependentBoundaryFlux anchor
      (d :: c :: vs) U h B :=
    (omegaIndependentFlux_refinement_iff anchor vs (d :: c :: vs)
      ha (fun v hv => Or.inr (Or.inr hv)) g h U E B hU).mp hFlux
  have hFluxSecond : OmegaIndependentBoundaryFlux anchor
      (c :: d :: vs) U h B :=
    (omegaIndependentFlux_refinement_iff anchor vs (c :: d :: vs)
      ha (fun v hv => Or.inr (Or.inr hv)) g h U E B hU).mp hFlux
  constructor
  · rw [hFirst.2.1]
    exact hFluxFirst
  · rw [hSecond.2.1]
    exact hFluxSecond

end Rootless
end LocalStar
