import ConsolidatedR63.HaarEnergyBridge
import ConsolidatedR63.CrossLimitEquivalence
import Rootless_Global.G744HaarCompletionRangePrinciples

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

theorem r64_haarRepresentable_has_energyLimit
    (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p)
    (h : r26HaarRepresentable p U) :
    ∃ E : TreeR QStar, r62EnergyConverges U.potential E := by
  obtain ⟨A, hA⟩ := h
  refine ⟨omegaHaarCompletion_energy p A, ?_⟩
  have he := congrArg (fun X : OmegaPinnedRealEnergyCarrier p => X.potential) hA
  rw [← he]
  exact omegaHaarCompletion_exhaustion_converges p A

theorem r64_haarRepresentable_has_crossLimit
    (p : OmegaNode TreeN.zero) (U V : OmegaPinnedRealEnergyCarrier p)
    (hU : r26HaarRepresentable p U)
    (hV : r26HaarRepresentable p V) :
    ∃ B : TreeR QStar,
      TreeR.ConvergesTo
        (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n)
          U.potential V.potential) B := by
  obtain ⟨A, hA⟩ := hU
  obtain ⟨B, hB⟩ := hV
  refine ⟨omegaHaarCompletion_pair p A B, ?_⟩
  have heU := congrArg (fun X : OmegaPinnedRealEnergyCarrier p => X.potential) hA
  have heV := congrArg (fun X : OmegaPinnedRealEnergyCarrier p => X.potential) hB
  rw [← heU, ← heV]
  exact omegaHaarCompletion_pair_converges p A B

theorem r64_haarRepresentable_sum_has_energyLimit
    (p : OmegaNode TreeN.zero) (U V : OmegaPinnedRealEnergyCarrier p)
    (hU : r26HaarRepresentable p U)
    (hV : r26HaarRepresentable p V) :
    ∃ E : TreeR QStar,
      r62EnergyConverges (fun x => U.potential x + V.potential x) E := by
  obtain ⟨EU, hu⟩ := r64_haarRepresentable_has_energyLimit p U hU
  obtain ⟨EV, hv⟩ := r64_haarRepresentable_has_energyLimit p V hV
  obtain ⟨B, hb⟩ := r64_haarRepresentable_has_crossLimit p U V hU hV
  exact ⟨EU + EV + omegaRealTwo * B,
    r63_sumEnergy_converges_of_crossLimit U.potential V.potential EU EV B hu hv hb⟩

theorem r64_haarRepresentable_direct_cauchySchwarz
    (p : OmegaNode TreeN.zero) (U V : OmegaPinnedRealEnergyCarrier p)
    (hU : r26HaarRepresentable p U)
    (hV : r26HaarRepresentable p V) :
    ∃ EU EV EUV : TreeR QStar,
      r62EnergyConverges U.potential EU ∧
      r62EnergyConverges V.potential EV ∧
      r62EnergyConverges (fun x => U.potential x + V.potential x) EUV ∧
      r62EnergyCrossValue EU EV EUV * r62EnergyCrossValue EU EV EUV ≤ EU * EV := by
  obtain ⟨EU, hu⟩ := r64_haarRepresentable_has_energyLimit p U hU
  obtain ⟨EV, hv⟩ := r64_haarRepresentable_has_energyLimit p V hV
  obtain ⟨EUV, huv⟩ := r64_haarRepresentable_sum_has_energyLimit p U V hU hV
  exact ⟨EU, EV, EUV, hu, hv, huv,
    r62_directEnergy_cauchySchwarz U.potential V.potential EU EV EUV hu hv huv⟩

#print axioms LocalStar.Rootless.r64_haarRepresentable_has_energyLimit
#print axioms LocalStar.Rootless.r64_haarRepresentable_has_crossLimit
#print axioms LocalStar.Rootless.r64_haarRepresentable_sum_has_energyLimit

#print axioms LocalStar.Rootless.r64_haarRepresentable_direct_cauchySchwarz
