import ConsolidatedR64.EnergyDomainAddClosure
import Rootless_Global.G745HaarTailStrength
import TreeAnalysis.LiftingPrinciples
import ConsolidatedR63.EnergyLimitTail

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless

theorem r65_tailTight_energyLimit_of_choice
    (hc : TreeR.ChoiceNN) (U : OmegaNode TreeN.zero → TreeR QStar)
    (ht : OmegaRealTailTight U) : r64HasEnergyLimit U := by
  exact TreeR.modulusFreeComplete_of_choice hc
    (fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n))
    ((r27TailTight_iff_exhaustion_cauchy U).mp ht)

theorem r65_energyLimit_iff_tailTight_of_choice
    (hc : TreeR.ChoiceNN) (U : OmegaNode TreeN.zero → TreeR QStar) :
    r64HasEnergyLimit U ↔ OmegaRealTailTight U := by
  constructor
  · rintro ⟨E, hE⟩
    exact r63_energyLimit_implies_tailTight U E hE
  · exact r65_tailTight_energyLimit_of_choice hc U

theorem r65_energyLimit_addClosed_of_choice (hc : TreeR.ChoiceNN) :
    r64EnergyLimitAddClosed := by
  intro U V hU hV
  have hu := (r65_energyLimit_iff_tailTight_of_choice hc U).mp hU
  have hv := (r65_energyLimit_iff_tailTight_of_choice hc V).mp hV
  exact r65_tailTight_energyLimit_of_choice hc _
    (omegaRealTailTight_add U V hu hv)

theorem r65_energyLimit_crossConvergent_of_choice (hc : TreeR.ChoiceNN) :
    r64EnergyLimitCrossConvergent := by
  exact (r64_energyLimit_addClosed_iff_crossConvergent).mp
    (r65_energyLimit_addClosed_of_choice hc)

#print axioms LocalStar.Rootless.r65_tailTight_energyLimit_of_choice
#print axioms LocalStar.Rootless.r65_energyLimit_iff_tailTight_of_choice
#print axioms LocalStar.Rootless.r65_energyLimit_addClosed_of_choice
#print axioms LocalStar.Rootless.r65_energyLimit_crossConvergent_of_choice
