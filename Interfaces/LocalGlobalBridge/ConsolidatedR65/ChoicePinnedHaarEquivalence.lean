import ConsolidatedR64.EnergyDomainAddClosure
import ConsolidatedR63.EnergyLimitTail
import Rootless_Global.G745HaarTailStrength
import TreeAnalysis.LiftingPrinciples

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless

theorem r65_pinned_haarRep_iff_hasEnergyLimit_of_choice
    (hc : TreeR.ChoiceNN) (p : OmegaNode TreeN.zero)
    (U : OmegaPinnedRealEnergyCarrier p) :
    r26HaarRepresentable p U ↔ r64HasEnergyLimit U.potential := by
  constructor
  · intro h
    have ht := (r27HaarRepresentable_iff_tail_of_choice hc p U).mp h
    exact TreeR.modulusFreeComplete_of_choice hc
      (fun n => omegaRealEnergyOn U.potential (omegaEdgeExhaustion n))
      ((r27TailTight_iff_exhaustion_cauchy U.potential).mp ht)
  · rintro ⟨E, he⟩
    exact (r27HaarRepresentable_iff_tail_of_choice hc p U).mpr
      (r63_energyLimit_implies_tailTight U.potential E he)

#print axioms LocalStar.Rootless.r65_pinned_haarRep_iff_hasEnergyLimit_of_choice
