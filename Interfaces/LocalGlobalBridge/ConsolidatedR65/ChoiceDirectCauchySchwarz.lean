import ConsolidatedR64.EnergyDomainAddClosure
import ConsolidatedR62.EnergyLimitCross
import Rootless_Global.G745HaarTailStrength
import TreeAnalysis.LiftingPrinciples

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless

theorem r65_tailTight_direct_cauchySchwarz_of_choice
    (hc : TreeR.ChoiceNN)
    (U V : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealTailTight U) (hV : OmegaRealTailTight V) :
    ∃ EU EV EUV : TreeR QStar,
      r62EnergyConverges U EU ∧
      r62EnergyConverges V EV ∧
      r62EnergyConverges (fun x => U x + V x) EUV ∧
      r62EnergyCrossValue EU EV EUV * r62EnergyCrossValue EU EV EUV ≤ EU * EV := by
  obtain ⟨EU, hu⟩ := TreeR.modulusFreeComplete_of_choice hc
    (fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n))
    ((r27TailTight_iff_exhaustion_cauchy U).mp hU)
  obtain ⟨EV, hv⟩ := TreeR.modulusFreeComplete_of_choice hc
    (fun n => omegaRealEnergyOn V (omegaEdgeExhaustion n))
    ((r27TailTight_iff_exhaustion_cauchy V).mp hV)
  obtain ⟨EUV, huv⟩ := TreeR.modulusFreeComplete_of_choice hc
    (fun n => omegaRealEnergyOn (fun x => U x + V x) (omegaEdgeExhaustion n))
    ((r27TailTight_iff_exhaustion_cauchy _).mp
      (omegaRealTailTight_add U V hU hV))
  exact ⟨EU, EV, EUV, hu, hv, huv,
    r62_directEnergy_cauchySchwarz U V EU EV EUV hu hv huv⟩

#print axioms LocalStar.Rootless.r65_tailTight_direct_cauchySchwarz_of_choice
